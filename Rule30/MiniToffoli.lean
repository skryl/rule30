import Rule30.MiniPorts

/-!
An autonomous three-site input. The rest of the row is independent
of all inputs. The first site's value traverses 642 linked writes
before combining with both distant bits. There is no later edit.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)

theorem translate (r : Row) (t : Nat) (i : Int) :
    right (right r 9) t i = right (run r 9) t (i+9) := by
  rw [← Ground.add,Ground.right,Ground.right,run_add]
  congr 1;omega

theorem initial_use (x : Bool) : Uses (source x) (-25696) x true := by
  have h := normal (pre x) true 0 (by simp [pre])
  rw [show 0+642=642 by decide,input] at h
  constructor
  · rw [source,translate];exact h.incoming
  · rw [source,translate];exact h.old
  · rw [source,translate];exact h.first_write
  · rw [source,translate];exact h.linked
  · rw [source,translate];exact h.second_old
  · rw [source,translate];exact h.second_write

theorem off {r : Row} {j i : Int} {z : Bool} (e : j<i) (t : Nat) :
    right (Forward.put r j z) t i = right r t i := by
  apply Spatial.cone
  intro l _
  rw [Forward.put,if_neg (by omega)]

theorem difference (r : Row) (j : Int) (z : Bool) (t : Nat) :
    right (Forward.put r j z) t j = (right r t j ^^ (z ^^ r j)) := by
  induction t with
  | zero => simp [Ground.right,run,Forward.put,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  | succ t ih =>
    rw [Ground.step,Ground.step,ih,off (by omega),off (by omega)]
    exact (show ∀ a b c d : Bool, localRule (a ^^ b) c d = (localRule a c d ^^ b)
      by decide) _ _ _ _

theorem joint (x h : Bool) : Uses (pair x h) (-25696) x h := by
  cases h with
  | true => rw [original];exact initial_use x
  | false =>
    have a := end_points (port_region x)
    rw [← Ground.add,← Ground.add,← Ground.add,← Ground.add,← Ground.add] at a
    constructor
    · rw [pair,off (by decide)];exact (initial_use x).incoming
    · exact a.1
    · rw [Bool.xor_false];exact a.2.1
    · rw [Bool.and_false];exact a.2.2.1
    · exact a.2.2.2.1
    · rw [Bool.and_false];exact a.2.2.2.2

def loaded (x h d : Bool) := Forward.put (pair x h) (-25736) d

theorem spelling (x h d : Bool) :
    loaded x h d = Forward.put (Forward.put
      (Forward.put (right base 9) (-16) x) (-25696) (!h)) (-25736) d := by
  rw [loaded,pair,single]

theorem blank (x h d : Bool) (i : Int) (hi : 2≤i) : loaded x h d i=false := by
  rw [spelling,Forward.put,if_neg (by omega),Forward.put,if_neg (by omega),
    Forward.put,if_neg (by omega)]
  have e : right base 9 i = right (fun _ => false) 9 i := by
    exact Spatial.cone (fun _ _ => exterior [] true _ (by omega))
  rw [e];rfl

theorem start (x h d : Bool) :
    loaded x h d (-16)=x ∧ loaded x h d (-25696)=(!h) ∧ loaded x h d (-25736)=d := by
  rw [spelling]
  simp [Forward.put]

theorem pending (x h : Bool) : pair x h (-25736)=false := by
  rw [pair,Forward.put,if_neg (by decide),single,Forward.put,if_neg (by decide)]
  have a : (Packet.evolve segment 9).testBit 0 = right base 9 (-25736) :=
    after block 9 (m:=1) (by decide) 0 (by decide)
  exact a.symm.trans (by decide +kernel)

structure ProductGate (v : Row) (x h d : Bool) : Prop where
  input : v (-16)=x
  control : v (-25696)=(!h)
  data : v (-25736)=d
  received : right v 17967 (-25682)=x
  first_old : right v 17976 (-25696)=h
  first_write : right v 17977 (-25696)=(x ^^ h)
  linked : right v 17995 (-25722)=(!(x && h))
  second_old : right v 18004 (-25736)=(!d)
  second_write : right v 18005 (-25736)=(d ^^ (x && h))

theorem product (x h d : Bool) : ProductGate (loaded x h d) x h d := by
  have h₁ := joint x h
  rcases start x h d with ⟨a,b,c⟩
  refine ⟨a,b,c,?_,?_,?_,?_,?_,?_⟩
  · rw [loaded,off (by decide)];exact h₁.incoming
  · rw [loaded,off (by decide)];exact h₁.old
  · rw [loaded,off (by decide)];exact h₁.first_write
  · rw [loaded,off (by decide)];exact h₁.linked
  · have o := h₁.second_old
    rw [show (-25696:Int)-40= -25736 by decide] at o
    rw [loaded,difference,o,pending]
    cases d <;> rfl
  · have o := h₁.second_write
    rw [show (-25696:Int)-40= -25736 by decide] at o
    rw [loaded,difference,o,pending]
    rw [Bool.xor_false,Bool.xor_comm]

end Rule30.Diagonal.Packets.Mini.Contact
