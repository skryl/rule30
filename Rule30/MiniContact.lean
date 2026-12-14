import Rule30.MiniEffect

/-!
A short interface check after the long one. All right continuations
are allowed. The chosen site now carries zero before the write,
then the input x. The next operand is one and the next target is zero.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Packet
open Ground (right)

private def widths (x : Bool) : List Nat :=
  if x then [94,91,87,82,78,73,70,66,63,59,55,51,48,43,39,34,29,23,18,15,10,4]
  else [94,90,87,82,76,73,69,64,59,56,52,48,44,40,34,30,25,21,17,11,8,3]

private def confirm (x : Bool) (k w d j : Nat) (z : Bool) :=
  let ms := (widths x).take k
  let bits := evolve (packet x) (3*k)
  decide (ms.length=k ∧ j+1+2*d≤w) &&
    Packet.check bits w 98 (packet x) ms && ((evolve bits d).testBit j == z)

private theorem value {r : Row} {a : Int} {x z : Bool} {k w d i : Nat}
    (h : Has r a 98 (packet x)) (c : confirm x k w d i z = true) :
    right r (3*k+d) (a+i) = z := by
  simp only [confirm,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  have e := h.checked c.1.2
  rw [c.1.1.1] at e
  have f := e.after d c.1.1.2 i (by omega)
  rw [← run_add,show a+↑(3*k:Nat)+d+i=a+i+↑(3*k+d:Nat) by omega] at f
  exact f.symm.trans c.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem certificate (x : Bool) :
    confirm x 12 48 1 40 false=true ∧
    confirm x 12 48 2 40 x=true ∧
    confirm x 18 21 2 14 true=true ∧
    confirm x 21 8 2 0 true=true ∧
    confirm x 22 3 0 0 false=true := by
  cases x <;> decide +kernel

theorem end_points {r : Row} {x : Bool} (h : Has r (-25736) 98 (packet x)) :
    right r 37 (-25696)=false ∧ right r 38 (-25696)=x ∧
    right r 56 (-25722)=true ∧ right r 65 (-25736)=true ∧ right r 66 (-25736)=false := by
  obtain ⟨a,b,c,d,e⟩ := certificate x
  have u := value h a
  have v := value h b
  have w := value h c
  have f := value h d
  have g := value h e
  exact ⟨u,v,w,f,g⟩

theorem sites (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a) :
    let r := restore (front (row xs x) a)
    right r 17976 (-25696)=false ∧ right r 17977 (-25696)=eval xs x a ∧
    right r 17995 (-25722)=true ∧ right r 18004 (-25736)=true ∧
    right r 18005 (-25736)=false := by
  have h := end_points (region xs x a le)
  rw [← Ground.add,← Ground.add,← Ground.add,← Ground.add,← Ground.add] at h
  exact h

end Rule30.Diagonal.Packets.Mini.Contact
