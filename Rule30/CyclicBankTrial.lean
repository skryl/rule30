import Rule30.CyclicBankMark

/-! For a marked trial, a single raw input edit or the corresponding
single edit at tick one gives the complete other orbit from that date.
Both later reads and both alarm tests are on the same rows. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

theorem marked.initial (u : List Bool) (x : Bool) :
    edit (trial u x) (pin ↑(ordinal u))=trial u (!x) := by
  have q := splice (tape (marked u x)) ↑(ordinal u) 0 0 (Or.inl rfl)
  simpa only [trial,seed,marked.flip,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero,run] using q

theorem marked.written (u : List Bool) (x : Bool) :
    run (trial u x) 1 (pin ↑(ordinal u)+1)=x := by
  have h := (generated (tape (marked u x)) ↑(ordinal u) 0).2
  rw [marked.last] at h
  exact h

theorem marked.reroute (u : List Bool) (x : Bool) (t : Nat) :
    run (edit (run (trial u x) 1) (pin ↑(ordinal u)+1)) t=run (trial u (!x)) (1+t) := by
  have h := restart (tape (marked u x)) ↑(ordinal u) 0 t
  dsimp only at h
  rw [marked.last,marked.flip] at h
  exact h

theorem marked.intervention (u : List Bool) (x : Bool) (t : Nat) :
    let i := ordinal u
    let y := edit (run (trial u x) 1) (pin ↑i+1)
    (late.fires (run y t) ↔ t=272*i+54 ∧ x=true) ∧
    (notice (later (seen y t))=true ↔ t=272*i+52 ∧ x=true) := by
  dsimp only
  have q := marked.alarm u (!x) (1+t)
  have w : seen (edit (run (trial u x) 1) (pin ↑(ordinal u)+1)) t=seen (trial u (!x)) (1+t) := by
    funext n j
    rw [seen,seen,marked.reroute,Nat.add_assoc]
  rw [marked.reroute,w,q.1,q.2,show ((!x)=false)=(x=true) by cases x <;> decide]
  exact ⟨and_congr_left (fun _ => by omega),and_congr_left (fun _ => by omega)⟩

theorem marked.reads (u : List Bool) (x : Bool) :
    let i := ordinal u
    receive (run (trial u x) (272*i+9))=(if x then [true,true] else []) ∧
    second (run (trial u x) (272*i+43))=(if x then [true,true,false,false] else []) := by
  dsimp only [trial,seed]
  rw [receive.exact,second.exact,if_pos (by omega),
    if_pos (show (272*ordinal u+43)%272=43 by omega),
    show (272*ordinal u+9)/272=ordinal u by omega,
    show (272*ordinal u+43)/272=ordinal u by omega,marked.last]
  cases x <;> exact ⟨rfl,rfl⟩

end Rule30.CyclicBank
