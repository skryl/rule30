import Rule30.CyclicScanEchoEdit

/-! One switched letter at the last live high record removes
its entire block from the simultaneous storage and the serial
readout at every subsequent scan. The rest of the tape survives. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

theorem sample.snoc {α : Type} (f : Nat → List α) (i k : Nat) :
    sample f i (k+1)=sample f i k++f (i+k) := by
  induction k generalizing i with
  | zero => simp [sample]
  | succ k ih =>
    rw [sample,ih]
    conv => rhs;rw [sample]
    rw [List.append_assoc,
      show i+1+k=i+(k+1) by omega]

variable {x : Row} {h : Int} {d : Nat} {u : Input} {b : Bool}

theorem Bank.delete (z : Bank (run x) h d (u++[(true,b)])) (e : Bool) (o a : Nat)
    (l : o≤d) (g : a≤fresh (d+(u.length+1)) o) :
    let m := u.length+1
    let j := rayAt h (d+m) d u.length
    let y := modified x j a
    stored e y h d m o=u.flatMap (result e) ∧
    (later e y h d m o).map (observe y (station h d o))=u.flatMap (result e) := by
  let m := u.length+1
  let j := rayAt h (d+m) d u.length
  let y := modified x j a
  have q := z u (true,b) [] rfl
  rw [show (u++[(true,b)]).length=m by simp [m]] at q
  have earlier (v : Input) (p : Pair) (w : Input) (f : u=v++p::w) :
      Record (run x) (rayAt h (d+m) d v.length) (limit (d+m) (d+v.length)) p ∧
      j+9<rayAt h (d+m) d v.length := by
    have k := z v p (w++[(true,b)]) (by simp [f,List.append_assoc])
    rw [show (u++[(true,b)]).length=m by simp [m]] at k
    refine ⟨k,?_⟩
    have : v.length<u.length := by simp [f]
    unfold j rayAt tap;omega
  have t := q.off (a:=a) (fresh (d+m) o) g (by unfold fresh limit tap;omega)
    (by unfold fresh;omega)
  have r := q.off (a:=a) (arrival (d+m) o u.length)
    (by unfold m fresh arrival tap at *;omega) (by unfold limit arrival tap;omega)
    (by unfold arrival tap;omega)
  rw [location] at r
  change stored e y h d (u.length+1) o=_ ∧
    (later e y h d (u.length+1) o).map (observe y (station h d o))=_
  dsimp only [stored,later]
  rw [sample.map,sample.snoc,sample.snoc,Nat.zero_add]
  have noSlot : blockAt e (y (fresh (d+m) o)) (j+↑(fresh (d+m) o))=[] := by
    unfold y j;rw [blockAt,t];rfl
  have noDates : blockDates e y (station h d o) (arrival (d+m) o u.length)=[] := by
    unfold y j;rw [blockDates,r];rfl
  unfold m at noSlot noDates
  rw [noSlot,noDates,List.map_nil,List.append_nil,List.append_nil]
  refine ⟨sample.read _ _ _ ?_,sample.read _ _ _ ?_⟩
  · intro v p w f
    obtain ⟨k,i⟩ := earlier v p w f
    rw [blockSame _ _ _ _ _ (by unfold m at i;omega)]
    exact (k.copy (fresh (d+m) o) (by unfold fresh limit tap;omega)
      (by unfold fresh;omega)).read e
  intro v p w f
  obtain ⟨k,i⟩ := earlier v p w f
  have p1 := location h (d+m) d o v.length
  rw [datesSame _ _ _ _ _ (by unfold m at *;omega)]
  have e1 := k.serial (t:=arrival (d+m) o v.length)
    (by unfold limit arrival tap;omega) (by unfold arrival tap;omega) e
  rw [p1] at e1;exact e1

end Rule30.CyclicScan.Echo
