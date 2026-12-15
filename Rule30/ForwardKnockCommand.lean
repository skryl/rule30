import Rule30.ForwardKnockRead

/-!
Each appendant has one physically implemented check per output
digit, preserving the next front interval. These checks all
return 01. The arm for the current width is still pending when
there are no more digits to write.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (data)
open Pulse (Word)
open CTS (Program Config)
open ForwardBounce (Desk coast)
open ForwardLocal (now)
open ForwardRhythm (Edge State Live Active Track Read Hit Write Signal)
open ForwardTandem (item)
open ForwardSlice (Device device)
open ForwardBeat (see clear first)

inductive During (d : Nat) (i : Int) : Word → Desk → Edge → Prop
  | check {b w x z t} : Check d z x i b t → see d x t≠clear → During d i (b::w) x z
  | later {b w x z t y} : Write d z b x t y → During d i w (coast d x t) y →
      During d i (b::w) x z

def Event (d : Nat) (D : Device) (s : State) :=
  ∃ e, Read d s.front s.carry e ∧
    ((CheckRead d s.marker e ∧ see d e.port.pose (first d e)≠clear) ∨
      ∃ b, e.bit=some b ∧ During d e.clock (item D s.slot b) (e.out d) s.marker)

inductive Covered (d : Nat) (i : Int) : Word → Desk → Edge → Prop
  | done {x z} : (∀ ⦃r⦄, Signal d z 1 r → now d x<r) → Covered d i [] x z
  | step {b w x z t y u} : Write d z b x t y → Check d z x i b u → see d x u=clear →
      Covered d i w (coast d x t) y → Covered d i (b::w) x z

variable {p : Program} {d O n : Nat} {s : State} {c : Config p} {v w : Word}
  {z : Edge} {i : Int} {x : Desk} {e : Hit} {b : Bool}

theorem Covered.silent (h : Covered d i v x z) : ¬During d i v x z := by
  intro r
  induction h with
  | done => cases r
  | step m k f _ ih =>
    cases r with
    | check l u =>
      obtain rfl := k.unique l
      exact u f
    | later l t =>
      obtain ⟨rfl,rfl⟩ := m.unique l
      exact ih t

theorem outputs (g : Track p O n w z) (h : Active p O true n w x i)
    (a : Held p n x) (v : Word) : Covered (data p).length i v x z := by
  induction v generalizing w x z with
  | nil =>
    apply Covered.done
    intro r f
    obtain ⟨_,m,t⟩ := g.signal 1
    obtain rfl := f.unique m
    have := h.between.2
    omega
  | cons b v ih =>
    obtain ⟨_,_,l,k,_,f⟩ := g.write h b
    have q := l
    obtain ⟨_,u,_⟩ := q
    obtain ⟨_,m,j,_⟩ := interval g h a u
    exact .step l m j (ih k f (a.coast ..))

theorem cover (h : Live O n s c)
    (l : Read (data p).length s.front s.carry e) (k : e.bit=some b) :
    Covered (data p).length e.clock (item (device p) s.slot b) (e.out (data p).length)
      s.marker := by
  cases b
  · rw [h.slot,h.label,ForwardTandem.instruction]
    exact .done (fun _ => before h.edge h.front l)
  have f := h.front
  have g := h.edge
  cases q : c.tape with
  | nil =>
    rw [q] at f
    obtain ⟨_,m,u,_⟩ := f.drain
    obtain rfl := l.unique m
    rw [k] at u
    contradiction
  | cons b w =>
    rw [q] at f g
    obtain ⟨_,m,u,_,a,r⟩ := f.pop
    obtain rfl := l.unique m
    obtain rfl := Option.some.inj (u.symm.trans k)
    exact outputs g.pop r (held a) _

theorem silent (h : Live O n s c) : ¬Event (data p).length (device p) s := by
  rintro ⟨_,l,⟨⟨_,m,_,k⟩,_⟩|⟨_,u,f⟩⟩
  · have v := before h.edge h.front l m
    exact (Nat.not_lt_of_le (ForwardBeat.first_le ..)) (Nat.lt_trans v k)
  exact (cover h l u).silent f

end Rule30.ForwardKnock
