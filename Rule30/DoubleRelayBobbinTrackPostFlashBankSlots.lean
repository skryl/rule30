import Rule30.DoubleRelayBobbinTrackPostFlashBankSource

/-! Each generated data pair can also be read independently on two
consecutive ticks of a single ray. Its dyadic return clock depends only
on the slot number, regardless of the total number of operands. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
set_option Elab.async false

def gap (i : Nat) := 2^((46*i+5).log2+1+(46*i+5))
def channel (n i : Nat) : Int := east n-92*↑i-2

theorem fast : gap 0=256 := by
  have l : 2≤(5:Nat).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have u : (5:Nat).log2<3 := (Nat.log2_lt (by decide)).mpr (by decide)
  change 2^((5:Nat).log2+1+5)=(256:Nat)
  rw [show (5:Nat).log2=2 by omega]

theorem service (v : Bits) {i : Nat} (h : i<v.length) (r : Nat) :
    let t := gap i*r+65*i+3
    let a := channel v.length i
    run (row v) t (a+↑t)=false ∧ run (row v) (t+1) (a+↑t+1)=v[i] := by
  have a (t : Nat) (k : Nat) :
      Ruler.frame (row v) (gap i*k+t) (channel v.length i)=
        Ruler.frame (row v) t (channel v.length i) := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.zero_add]
    | succ k ih =>
      have q := RayPeriod.blank (blank v) (46*i+5) ((46*i+5).log2+1)
        Nat.lt_log2_self (gap i*k+t) (channel v.length i) (by unfold channel;omega)
      rw [Nat.mul_succ,show gap i*k+gap i+t=gap i*k+t+gap i by omega]
      exact q.trans ih
  have b := live v 0 h
  have c := b.low
  have d := b.again
  simp only [shift,Nat.mul_zero,Nat.zero_add,Int.ofNat_zero,Int.add_zero] at c d
  have f := a (65*i+3) r
  have g := a (65*i+4) r
  rw [Ruler.frame,Ruler.frame,show channel v.length i+↑(65*i+3:Nat)=pin v.length i+1
    by unfold pin channel;omega,c] at f
  rw [Ruler.frame,Ruler.frame,show channel v.length i+↑(65*i+4:Nat)=pin v.length i+2
    by unfold pin channel;omega,d] at g
  dsimp only
  rw [show gap i*r+65*i+3=gap i*r+(65*i+3) by omega,f,
    show gap i*r+(65*i+3)+1=gap i*r+(65*i+4) by omega,
    show channel v.length i+↑(gap i*r+(65*i+3):Nat)+1=
      channel v.length i+↑(gap i*r+(65*i+4):Nat) by omega]
  exact ⟨rfl,g⟩

/-- The synchronized reader issues one request per slot, in order.
In particular it takes no input word apart from the physical row. -/
def slotTime (n k : Nat) := period n*(k/n)+65*(k%n)+4
def slot (x : Row) (n k : Nat) :=
  run x (slotTime n k) (channel n (k%n)+↑(slotTime n k))

theorem requested (v : Bits) (p : 0<v.length) (k : Nat) :
    slot (row v) v.length k=v[k%v.length]'(Nat.mod_lt _ p) := by
  have z := (live v (k/v.length) (Nat.mod_lt k p)).again
  unfold slot slotTime
  rw [show period v.length*(k/v.length)+65*(k%v.length)+4=
    period v.length*(k/v.length)+(65*(k%v.length)+4) by omega]
  refine Eq.trans ?_ z
  apply congrArg (run (row v) _)
  unfold channel pin shift
  omega

theorem ordered {n : Nat} (p : 0<n) (k : Nat) :
    slotTime n k<slotTime n (k+1) := by
  have e := Nat.mod_add_div k n
  have f := Nat.mod_add_div (k+1) n
  have u := Nat.mod_lt k p
  have w := Nat.mod_lt (k+1) p
  have a := wide n
  have b := large n
  unfold slotTime
  have g : k/n≤(k+1)/n := (Nat.le_div_iff_mul_le p).mpr (Nat.le_succ_of_le (Nat.div_mul_le_self _ _))
  rcases Nat.eq_or_lt_of_le g with h|h
  · rw [h] at e ⊢
    omega
  have r := Nat.mul_le_mul_left (period n) h
  rw [Nat.mul_succ] at r
  omega

def pulseWord (m : Nat) : Bits := true::List.replicate m false

/-- The actual requests on the unedited trajectory can have every
positive least period, measured in requests. -/
theorem sparse (m k : Nat) :
    slot (row (pulseWord m)) (m+1) k=true ↔ k%(m+1)=0 := by
  have l : (pulseWord m).length=m+1 := by simp [pulseWord]
  have q := requested (pulseWord m) (by omega) k
  rw [←l,q]
  suffices r : ∀ j,∀ p : j<(pulseWord m).length,(pulseWord m)[j]=true ↔ j=0 from r _ (Nat.mod_lt _ (by omega))
  intro j p
  cases j <;> simp [pulseWord]

theorem least (m : Nat) :
    let z := slot (row (pulseWord m)) (m+1)
    (∀k,z (k+(m+1))=z k) ∧
    ∀d,0<d → (∀k,z (k+d)=z k) → m+1≤d := by
  dsimp only
  constructor
  · intro k
    apply Bool.eq_iff_iff.mpr
    rw [sparse,sparse,Nat.add_mod_right]
  intro d h e
  have r := e 0
  rw [Nat.zero_add] at r
  have a := (sparse m d).mp (r.trans ((sparse m 0).mpr (by simp)))
  exact Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero a)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
