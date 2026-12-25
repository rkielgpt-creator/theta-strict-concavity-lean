module

public import CenterEval

@[expose] public section
namespace ThetaConcavity.CompactProof
open Real Finset ThetaConcavity.Coefficients ThetaConcavity.ComplexAnalysis
open ThetaConcavity.Taylor ThetaConcavity.Compact ThetaConcavity.Interval
noncomputable section

def roundedData : List (ℤ×ℤ) := [(44669690046712344407,44669690046712344410), (-1673050077470325686872,-1673050077470325686477), (27072094448514142898562,27072094448514142934999), (-225492115138526297280532,-225492115138526295297966), (578836758210679354665499,578836758210679468292277), (9254304421307328483873455,9254304421307336263963170), (-147604724174276832297378703,-147604724174276329141618254), (1345562653908559696596568340,1345562653908587150813431970), (-10620360453934041013080002075,-10620360453932780589807729665), (84245083727735061156189246949,84245083727785141081752217616), (-660551622379581342138968145899,-660551622377784310946648166723), (4705231077005051571606340868354,4705231077067156986546626541160), (-28077713379619183765730188578403,-28077713377366264776509437532933), (122415188972142031562180519277383,122415189063612707862111474193042), (-150476770016787702767503394846271,-150476765917176335428771009824316), (-4126166516777242038877790218389823,-4126166326975650590311363093467247), (59352359442886268828314220796088908,59352368021604847040369687046766664), (-556896133283956041545458483444929686,-556895765312550821782725070847123148), (4376936096736787063444640645845141760,4376950935072595017870681133232727328), (-31552245712957454673183944934723361776,-31551683238867753524028555401588848659), (220857836652952429680296098540127446853,220877975117117668584022551725641019546), (-1553664223331286573307111288059491258605,-1552977350382038406070418495973886823086), (11021773279031245292194480228581009356650,11044393862670290196286945236544780532033)]

def rounded (n : ℕ) : QI :=
  let p := roundedData[n]?.getD (0,0)
  ⟨(p.1:ℚ)/10^20,(p.2:ℚ)/10^20⟩

def fastTermI (n m : ℕ) : QI :=
  QI.mul (expBracket m) (QI.mul (qBracket m) (centerBracket (fastCoeffs (2*n)) (qBracket m)))

theorem fastTerm_sound {n : ℕ} (hn : n≤22) (m : ℕ) :
    Mem (term n m) (fastTermI n m).toReal := by
  unfold term fastTermI
  rw [mul_assoc,pstep_evalList,← fastCoeff_eq (by omega : 2*n≤44)]
  exact QI.mul_sound (expBracket_sound m) (QI.mul_sound (qBracket_sound m)
    (centerBracket_sound _ (qBracket_sound m) (by unfold qBracket;positivity)))

def fastFiniteI (n : ℕ) : ℕ → QI
  | 0 => QI.pt 0
  | k+1 => QI.add (fastFiniteI n k) (fastTermI n (k+1))

theorem fastFinite_sound {n : ℕ} (hn : n≤22) (k : ℕ) :
    Mem (∑ j ∈ Finset.range k, term n (j+1)) (fastFiniteI n k).toReal := by
  induction k with
  | zero => simpa [fastFiniteI] using QI.pt_sound 0
  | succ k ih =>
    rw [Finset.sum_range_succ,fastFiniteI]
    exact QI.add_sound ih (fastTerm_sound hn (k+1))

def fastAbsCoeffSumQ (n : ℕ) : ℚ :=
  ((List.range (n+2)).map (fun j => |(((fastCoeffs n)[j]?.getD 0:ℤ):ℚ)|)).sum

def fastTailRadiusQ (n : ℕ) : ℚ :=
  2*fastAbsCoeffSumQ (2*n)*(4*13^2:ℚ)^(2*n+2)*(1/20:ℚ)^(169:ℕ)

def fastBracket (n : ℕ) : QI :=
  ⟨((fastFiniteI n 12).lo-fastTailRadiusQ n)/((2*n).factorial:ℚ),
    ((fastFiniteI n 12).hi+fastTailRadiusQ n)/((2*n).factorial:ℚ)⟩

theorem fastTailRadius_eq {n : ℕ} (hn : n≤22) : fastTailRadiusQ n=tailRadiusQ n := by
  simp [fastTailRadiusQ,tailRadiusQ,fastAbsCoeffSumQ,absCoeffSumQ,fastCoeff_eq (by omega : 2*n≤44)]

theorem fastBracket_sound {n : ℕ} (hn : n≤22) :
    Mem (evenCoeff n) (fastBracket n).toReal := by
  have hf := fastFinite_sound hn 12
  have ht := abs_le.mp (true_tail_bound hn)
  have he := phi_coeff_exact n
  have hs := term_summable n
  change ((2*n).factorial:ℝ)*evenCoeff n = ∑' k : ℕ, term n (k+1) at he
  rw [← hs.sum_add_tsum_nat_add 12] at he
  have hf0 : (0:ℝ)<((2*n).factorial:ℝ) := by positivity
  have hd : (tailRadiusQ n:ℝ)=2*tailTermMajor n 13 := tailRadiusQ_cast n
  simp only [Mem,QI.toReal] at hf
  unfold Mem fastBracket QI.toReal
  rw [fastTailRadius_eq hn]
  push_cast
  rw [hd]
  constructor
  · apply (div_le_iff₀ hf0).2
    linarith [hf.1,ht.1,he]
  · apply (le_div_iff₀ hf0).2
    linarith [hf.2,ht.2,he]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rounded_check (n : Fin 23) :
    (rounded n).lo ≤ (fastBracket n).lo ∧
      (fastBracket n).hi ≤ (rounded n).hi := by
  fin_cases n <;> decide +kernel

theorem actual_rounded {n : ℕ} (hn : n≤22) : Mem (evenCoeff n) (rounded n).toReal := by
  have hc := rounded_check ⟨n,by omega⟩
  have hb := fastBracket_sound hn
  unfold Mem QI.toReal at hb ⊢
  exact ⟨(by exact_mod_cast hc.1 : ((rounded n).lo:ℝ)≤((fastBracket n).lo:ℝ)).trans hb.1,
    hb.2.trans ((Rat.cast_le (K:=ℝ)).2 hc.2)⟩

def scaledFactorQ (j n : ℕ) : ℚ := ((n+j).factorial:ℚ)/(n.factorial:ℚ)*t0^n

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem scaled_rounded_check : ∀ j : Fin 5, ∀ n : Fin 19,
  |scaledFactorQ j n * (rounded (n.val+j.val)).lo-rationalCoeff (coeffList j) (scale:ℚ) n| ≤ 1/100000000 ∧
  |scaledFactorQ j n * (rounded (n.val+j.val)).hi-rationalCoeff (coeffList j) (scale:ℚ) n| ≤ 1/100000000 := by
  decide +kernel

theorem actual_coeff_accuracy : coeffAccuracy := by
  intro j n
  let f : ℝ := ((n.val+j.val).factorial:ℝ)/(n.val.factorial:ℝ)*(441/40000:ℝ)^n.val
  have hf : 0≤f := by dsimp [f]; positivity
  have hround := actual_rounded (n:=n.val+j.val) (by omega)
  have hc := scaled_rounded_check j n
  have hcast : (scaledFactorQ j n:ℝ)=f := by unfold scaledFactorQ t0; dsimp [f];push_cast;rfl
  have hcl : |f*((rounded (n.val+j.val)).lo:ℝ)-(rationalCoeff (coeffList j) (scale:ℚ) n:ℝ)| ≤ 1/100000000 := by
    rw [← hcast]
    have h := (Rat.cast_le (K:=ℝ)).2 hc.1
    push_cast at h
    exact h
  have hch : |f*((rounded (n.val+j.val)).hi:ℝ)-(rationalCoeff (coeffList j) (scale:ℚ) n:ℝ)| ≤ 1/100000000 := by
    rw [← hcast]
    have h := (Rat.cast_le (K:=ℝ)).2 hc.2
    push_cast at h
    exact h
  rw [dcoeff_factorial]
  have he : ((n.val+j.val).factorial:ℝ)/(n.val.factorial:ℝ)*evenCoeff (n.val+j.val)*(441/40000:ℝ)^n.val =
      f*evenCoeff (n.val+j.val) := by dsimp [f];ring
  rw [he]
  unfold Mem QI.toReal at hround
  have hl := mul_le_mul_of_nonneg_left hround.1 hf
  have hh := mul_le_mul_of_nonneg_left hround.2 hf
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp hcl).1]
  · linarith [(abs_le.mp hch).2]

theorem compact_theta_negative {t : ℝ} (ht : 0≤t) (ht1 : t≤441/40000) :
    D3 analyticS t < 0 :=
  compact_negative_of_coeff_accuracy actual_coeff_accuracy ht ht1

end
end ThetaConcavity.CompactProof
