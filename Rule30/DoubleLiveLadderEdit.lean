import Rule30.DoubleLiveLadderFirst
import Rule30.DoubleLiveCycleRelayEdit

/-!
Edit exactly one physical cell at the first strobe after an empty-X
test. The original return switches to the opposite legal transfer
on the same ray. Realignment of lower unary bits can require extra
full periods. The written direction and every higher bit can be
compared at the original time without any realignment.
-/
namespace Rule30.Two.Ladder
open Ruler (frame front add)
open Rotor.Front.Pair.Compass
open LiveCycle.Relay (flip flipped)
open LiveCycle (view Quiet)

variable {x y : Row} {r q : Nat → Int} {a d : Int} {i n t k : Nat}

theorem Field.below (f : Field r x) (h : ∀ j>0, x j=false) (i : Nat) : r i≤0 := by
  by_cases b : r i≤0
  · exact b
  have z : r i>0 := by omega
  exact False.elim ((f.rays i).1 (((Pulse.dark h _).2 _ z).trans (h _ z).symm))

private theorem Tail.recover (h : Tail x d) (t : Nat) (p : a≤0) :
    ∃ s : Nat, s<310 ∧ ∃ b, Tail (frame (flip (frame x t) a) s) b := by
  let s := (310-t%310)%310
  let u := (t+s)/310
  let m := (d-a).toNat+2*(t+s)+1
  let b := d-155*↑m
  have e : t+s=310*u := by unfold u s;omega
  refine ⟨s,by unfold s;omega,b,?_,?_⟩
  · intro j l
    have g : frame (flip (frame x t) a) s j=frame (frame x t) s j := by
      apply light_cone
      intro z _ r
      rw [LiveCycle.Relay.flip,decide_eq_false (by unfold b m at l;omega),Bool.xor_false]
    rw [g,←add,h.west_at _ _ (by unfold b m at l;omega),e]
    change beat (wall d) u j=wall b j
    rw [wall_return,wall,wall]
    congr 2
    unfold b;omega
  have z : ∀ j>0, flip (frame x t) a j=false := by
    intro j g
    rw [LiveCycle.Relay.flip,decide_eq_false (by omega),Bool.xor_false,(Pulse.dark h.dark _).2 _ g]
  exact (Pulse.dark z _).2

theorem Tail.edited (h : Tail x d) (t : Nat) (p : a≤0) {k : Nat} (v : 0<k) :
    ∃ q, Field q (beat (flip (frame x t) a) k) := by
  obtain ⟨s,l,b,g⟩ := h.recover t p
  obtain ⟨q,m⟩ := g.launch (310*k-s)
  rw [←add,show s+(310*k-s)=310*k by omega] at m
  exact ⟨q,m⟩

theorem Field.same_tap (f : Field r x) (g : Field q y) (e : Rightmost y x (r i)) :
    q i=r i := by
  apply (g.rays i).unique
  have h := front e (310*2^i)
  constructor
  · exact (show ∀ a b c d : Bool, a≠b → b≠c → d≠c → a≠d by decide) _ _ _ _
      h.1 (f.rays i).1 e.1
  intro j l
  rw [h.2 _ l,(f.rays i).2 _ l,e.2 _ l]

theorem Flat.edited {o : Bool} (h : Flat x a o k) (e : Rightmost y x a) :
    Flat y a (!o) k := by
  have z (t : Nat) : beat y t a=(!beat x t a) :=
    (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ (front e _).1
  exact ⟨fun t l => by rw [z,h.1 _ l],by rw [z,h.2]⟩

theorem Window.realign (h : Window r x i n false (2*n))
    (e : Rightmost y x (r i)) (f : Field q y) :
    q i=r i ∧ Flat y (r i) true (2*n) ∧
      ∃ w, w<2^(n+1) ∧ Window q (beat y (P (i+1)*w)) i n true (2*n) := by
  have u := h.field.same_tap f e
  have g : Flat y (r i) true (2*n) := h.raw.edited e
  refine ⟨u,g,?_⟩
  rw [←u] at g
  obtain ⟨w,l,m⟩ := f.reserve i n (horizon i true (2*n))
  have c := f.copy (k:=0) (by rw [beat_zero];exact g : Flat (beat y 0) (q i) true (2*n)) w
  rw [Nat.zero_add] at c
  refine ⟨w,l,f.after _,h.enough,h.odd,h.room,h.short,by simp [high],c,?_,?_⟩
  · rw [←combine,Nat.add_comm];exact m
  intro _
  rw [Nat.add_sub_cancel]
  exact (f.after _).complement c

def gap (i n : Nat) := P i-2*n

def changed (x : Row) (a : Int) (i n : Nat) :=
  beat (flip (beat x 1) a) (gap i n-1)

theorem Window.edit (h : Window r (frame x t) i n true 0) (z : Tail x d) :
    let a := r i
    let v := changed (frame x t) a i n
    let u := beat (frame x t) (gap i n)
    Window r u i n false (2*n) ∧ Rightmost v u a ∧
      flip (beat (frame x t) 1) a a=true ∧ beat (frame x t) 1 a=false ∧
      ∃ q, q i=a ∧ Flat v a true (2*n) ∧
        ∃ w, w<2^(n+1) ∧ Window q (beat v (P (i+1)*w)) i n true (2*n) := by
  have b := h.short
  unfold high at b
  have p : 1<gap i n := by unfold gap;omega
  have g := h.reverse.2.1
  have e := front (flipped (beat (frame x t) 1) (r i)) (310*(gap i n-1))
  change Rightmost (changed (frame x t) (r i) i n)
    (beat (beat (frame x t) 1) (gap i n-1)) (r i) at e
  rw [←combine,show 1+(gap i n-1)=gap i n by omega] at e
  have l := h.field.below (Pulse.dark z.dark t).2 i
  obtain ⟨q,f⟩ := z.edited (t+310*1) l (k:=gap i n-1) (by omega)
  rw [add] at f
  have a : beat (frame x t) 1 (r i)=false := h.raw.zero.2
  exact ⟨g,e,by rw [LiveCycle.Relay.flip,decide_eq_true rfl,a];rfl,a,q,g.realign e f⟩

end Rule30.Two.Ladder
