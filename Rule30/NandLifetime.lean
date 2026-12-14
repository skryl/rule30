import Rule30.NandVectors

/-!
Replace an entire vector at the original first write.
Every later sweep, including arbitrarily many expansions
to additional addresses, retains the difference at every
replaced ray. This is one comparison orbit.
-/
namespace Rule30.NandPair.Sweep.Array
open Pulse BlockReturn
open Forward (put)

variable {i m n : Nat}

theorem dates (h : m ≤ n) (phase : Nat) :
    date m 0 ≤ date n phase ∧ period (loc m) ∣ date n phase-date m 0 := by
  have le := loc_le h
  have pd : period (loc m) ∣ period (loc n) :=
    Nat.pow_dvd_pow 2 (by omega : 3+(252+466*loc m) ≤ 3+(252+466*loc n))
  have sl : span (loc m) ≤ span (loc n) := Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega : 3+(252+466*loc m) ≤ 3+(252+466*loc n)))
  have ep : epoch (loc m) 0 ≤ epoch (loc n) phase :=
    Nat.mul_le_mul (by omega : 3*loc m+0 ≤ 3*loc n+phase) sl
  have dm : period (loc m) ∣ epoch (loc m) 0 :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_refl _) _) _
  have dn : period (loc m) ∣ epoch (loc n) phase :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd pd _) _
  unfold date whenAt clock
  constructor
  · omega
  rw [show epoch (loc n) phase+312*loc n-(epoch (loc m) 0+312*loc m) =
      (epoch (loc n) phase-epoch (loc m) 0) + 312*(loc n-loc m) by omega]
  exact Nat.dvd_add (Nat.dvd_sub dn dm) (aligned h)

theorem repeat_future {r : Row} (h : Blank r (3:Nat)) (hi : i ≤ m) (hn : m ≤ n)
    (phase d : Nat) :
    cell r (date n phase-date m 0+d) (address i) = cell r d (address i) := by
  have mon := loc_le hi
  have bound : -(↑(252+466*loc m:Nat):Int) ≤ address i := by
    unfold address left;omega
  have rep (k : Nat) :
      cell r (d+k*period (loc m)) (address i) = cell r d (address i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,period,periodic h _ _ _ bound]
      exact ih
  obtain ⟨j,e⟩ := (dates hn phase).2
  rw [e,Nat.add_comm,Nat.mul_comm]
  exact rep _

theorem delta (f : Nat → Slot) (u : Nat → Bool) (hi : i ≤ m) (hn : m ≤ n)
    (phase d : Nat) (short : d ≤ 20) :
    let a := address i
    let r := tape m f
    let t := date m 0 + 160
    cell (firstEdits m m f u) (date n phase-date m 0+d) a =
      (u i ^^ cell r t a ^^ cell r (t+d) a) := by
  intro a r t
  rw [repeat_future (support _ _ _ _) hi hn]
  have local_ : cell (firstEdits m m f u) d a = replace r a t (u i) (t+d) a := by
    rw [replace,Nat.add_sub_cancel_left]
    apply light_cone
    intro j lo high
    have e := local_edit (r:=cell r t) hi j (by unfold a at lo;omega) (by unfold a at high;omega)
      (by decide : (0:Int) ≤ 0) (by decide) u
    rw [Int.add_zero] at e
    exact e
  rw [local_,(effect _ _ _ (by omega : t ≤ t+d)).2]

/-- A single simultaneous replacement with u. No subsequent
interventions. The two independently encoded control vectors
act on the replacement at every later pass. -/
theorem forever (f : Nat → Slot) (u : Nat → Bool) (hi : i ≤ m) (hn : m ≤ n) :
    let r := firstEdits m m f u
    let a := address i
    let dt := fun phase => date n phase-date m 0
    cell r (dt 0) a = u i ∧
    cell r (dt 1) a = u i ∧
    cell r (dt 1+19) a = (u i ^^ (f i).second) ∧
    cell r (dt 2+19) a = (u i ^^ (f i).second) ∧
    cell r (dt 2+20) a = (u i ^^ (f i).first) := by
  have z := delta f u hi hn
  have aa := z 0 0 (by decide)
  have bb := z 1 0 (by decide)
  have cc := z 1 19 (by decide)
  have dd := z 2 19 (by decide)
  have ee := z 2 20 (by decide)
  have obs := visit (code m f) true hi 0
  have e := initialized f hi
  rw [e.1,e.2] at obs
  have q : cell (tape m f) (date m 0+160) (address i) = ((f i).data ^^ (f i).first) := by
    simpa [one] using obs.writes.1
  have w : cell (tape m f) (date m 0+160+19) (address i) =
      ((f i).data ^^ (f i).first ^^ (f i).second) := by
    simpa only [one,two,Bool.not_not] using obs.later
  have l : cell (tape m f) (date m 0+160+20) (address i) = (f i).data := obs.restored
  simp only [Nat.add_zero,q,w,l] at aa bb cc dd ee
  have first : ∀ a b : Bool, (a ^^ b ^^ b)=a := by decide
  have second : ∀ a b c : Bool, (a ^^ b ^^ (b ^^ c))=(a ^^ c) := by decide
  have last : ∀ a b c : Bool, (a ^^ (b ^^ c) ^^ b)=(a ^^ c) := by decide
  rw [first] at aa bb
  rw [second] at cc dd
  rw [last] at ee
  exact ⟨aa,bb,cc,dd,ee⟩

end Rule30.NandPair.Sweep.Array
