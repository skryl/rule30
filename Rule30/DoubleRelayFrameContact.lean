import Rule30.DoubleRelayFrameSwitch

/-!
The sign written during the fourth remainder instruction reaches
the PC at tick 130. Reversing that single sign changes the actual
choice of opcode and the low digit written back to the operand site.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site flow)
open Fixed (Bits)
open Recurrent (toggle)

def body (b : Bool) (bs : Bits) := deck (.bias b::suffix bs)
def trigger (b : Bool) (bs : Bits) := Fixed.digit b::opening bs
def head (m : Nat) (bs : Bits) := site m (11+(deck (suffix bs)).length)
def cut (s : Int) (x : Row) := toggle (run x 128) (s-88)

variable {m : Nat} {bs : Bits} {x : Row} {b q : Bool}

theorem shape (b : Bool) (bs : Bits) :
    body b bs=(Role.bias b).tagged++[0,0,0]++trigger b bs := by
  rw [body,expansion,List.append_assoc]
  cases b <;> rfl

theorem position (m : Nat) (b : Bool) (bs : Bits) :
    site m (body b bs).length=head m bs ∧
    site m (trigger b bs).length=head m bs-81 ∧
    site m (opening bs).length=head m bs-90 ∧
    site m (deck (suffix bs)).length=head m bs-99 := by
  change site m ((Role.bias b).record++deck (suffix bs)).length=_ ∧ _
  rw [List.length_append,digits,trigger,opening,List.length_cons,List.length_cons]
  unfold head site Window.center
  omega

theorem armed (h : At m x (body b bs) q) :
    At m (run x 117) (trigger b bs) q := by
  rw [shape] at h
  have a := consume h
  rw [joined,transparent _ q,show flow [0,0,0] q=q by cases q <;> rfl] at a
  exact a

theorem command (b q : Bool) : OutPort.sign (Fixed.digit b) q=mix b q := by
  cases b <;> cases q <;> rfl

theorem pass (h : At m x (body b bs) q) : At m (run x 130) (opening bs) (mix b q) := by
  have a : At m (run x 117) (Fixed.digit b::opening bs) q := armed h
  rw [show 130=117+13 by decide,run_add,←command]
  exact a.next

theorem cutAt (x : Row) (m : Nat) (b : Bool) (bs : Bits) :
    cut (head m bs) x=Wire.changed m (trigger b bs) (run x 117) := by
  rw [cut,Wire.changed,←run_add,(position m b bs).2.1,
    show head m bs-81-7=head m bs-88 by omega]

theorem forced (h : At m x (body b bs) q) :
    At m (run (cut (head m bs) x) 2) (opening bs) (!mix b q) := by
  have a : At m (run x 117) (Fixed.digit b::opening bs) q := armed h
  rw [cutAt x m b bs,←command]
  exact a.force

theorem contact (h : At m x (body b bs) q) :
    let s := head m bs
    let r := mix b q
    x s=q ∧ x (s-62)=b ∧ run x 117 (s-99)=b ∧ run x 117 (s-81)=q ∧
      run x 128 (s-88)=r ∧ run x 130 (s-90)=r ∧ run x 143 (s-99)=r := by
  have a := h.bit
  have t := (position m b bs)
  rw [t.1] at a
  have e : x (head m bs-62)=b := by
    have v := h
    rw [body,expansion] at v
    have z := (probe (a:=true) (b:=false) (c:=b) v).2.2
    change x (site m (Role.tagged (.bias b)++_).length-62)=b at z
    rw [←expansion,←body,t.1] at z
    exact z
  have z := armed h
  have d := z.bit
  have p := z.mark
  have f := z.wrote
  rw [Wire.high,←trigger,t.2.1,show head m bs-81-18=head m bs-99 by omega,
    show decide (2≤(Fixed.digit b).val)=b by cases b <;> rfl] at p
  rw [t.2.1] at d
  rw [Wire.sign,←trigger,t.2.1,show head m bs-81-7=head m bs-88 by omega,←run_add,command] at f
  have g := (pass h).bit
  have l := (pass h).copy.bit
  rw [t.2.2.1] at g
  rw [←run_add,t.2.2.2] at l
  exact ⟨a,e,p,d,f,g,l⟩

theorem switch (e : bs=[] ∨ Peak bs) (h : At m x (body b bs) q) :
    let s := head m bs
    let r := mix b q
    let y := cut s x
    run x 128 (s-88)=r ∧ y (s-88)=(!r) ∧
      Branch m (run x 130) bs r ∧ Branch m (run y 2) bs (!r) ∧
      run x 143 (s-99)=r ∧ run y 15 (s-99)=(!r) := by
  have a := (contact h).2.2.2.2
  have g := branch e (forced h)
  have v := g.emitted.bit
  rw [←run_add,(position m b bs).2.2.2] at v
  refine ⟨a.1,?_,branch e (pass h),g,a.2.2,v⟩
  rw [cut,toggle,if_pos rfl,a.1]

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
