import Rule30.BobbinLogicReturnWingsRackPrefix

/-! Interior controls must be suffix-free as well. The argument
uses the exit histories, which determine the drive of any shared
suffix. The first control and all nonterminal controls are included. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Action (act below)
open Drift (Sends)
set_option Elab.async false

def Nest (x y : Tape) := Aligned x.reverse y.reverse

namespace Nest
variable {x y a b c s t : Tape}

theorem iff : Nest x y ↔ x <:+ y ∨ y <:+ x := by
  simp only [Nest,Aligned,List.reverse_prefix]

theorem restrict (h : Nest x y) (l : a <:+ x) (r : b <:+ y) : Nest a b :=
  Aligned.restrict h l.reverse r.reverse

theorem strip (h : Nest (x ++ c) (y ++ c)) : Nest x y := by
  rw [Nest,List.reverse_append,List.reverse_append] at h
  exact h.strip

theorem pass (h : a <:+ b) (e : act a s=act b t) : below a s <:+ below b t := by
  obtain ⟨c,rfl⟩ := h
  rw [Action.append] at e
  have g := congrArg (act (Action.inv s.length a)) e
  rw [←Action.append,←Action.append,(Action.inverse _ _ _ rfl).1,
    (Action.inverse _ _ _ (by rw [←Action.length a,←e,Action.length])).1] at g
  rw [below.product,g]
  exact List.suffix_append _ _

theorem after (h : Nest x y) (l : Sends s x c a) (r : Sends t y c b) : Nest a b := by
  have v := l.1.trans r.1.symm
  rw [←l.2,←r.2,iff]
  exact Or.imp (fun i => pass i v) (fun i => pass i v.symm) (iff.mp h)

end Nest

private theorem headAtOne {g : Code} {n : Nat} {f : Bool → Code} {a : Bool → Data}
    (e : Fits initial f a g (n+1)) :
    Sends (port 0 true false ++ [1]) (g 0) (lanePath false false) (Suffix.rotate 1 A) := by
  rw [Fits] at e
  have u : Sends (port 0 true false ++ [0]) (g 0) (inside 0 false ++ [0]) A := by
    have w := e.1 false
    rw [initial,beginWord,show fill false=0 from rfl,Reel.ticks,Action.rep,List.append_nil] at w
    exact w
  obtain ⟨l,r⟩ := u
  rw [Action.extend,act,act] at l
  rw [below.append,below,below] at r
  have t := congrArg List.getLast? l
  simp only [List.getLast?_concat] at t
  have q := Option.some.inj t
  have k := List.append_inj_left l (by rw [Action.length];rfl)
  constructor
  · rw [Action.extend,act,k,Action.translate,q];rfl
  rw [below.append,below,below,Suffix.shifted,Suffix.offsets,r]

private theorem tailSeparate {w : Tape} : ¬ Nest (Suffix.rotate 1 A) (w ++ C) := by
  intro h
  have k := h.restrict (List.suffix_rfl) (List.suffix_append w C)
  exact (show ¬ Nest (Suffix.rotate 1 A) C by
    rw [Nest.iff]
    decide +kernel) k

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}

/-- A fixed suffix-comparable pair of gap words cannot occupy two
different positions. Positions range from 0 to the last interior gap. -/
theorem suffixFree (h : Orbit p R) {t n v m : Nat} {g r : Code}
    (e : R t (n+1) g) (d : R v (m+1) r)
    {i j : Nat} (lt : i<j) (li : i<n) (le : j<m) :
    ¬ Nest (g i) (r j) := by
  induction i generalizing j n g t m v r with
  | zero =>
    obtain ⟨f,s,_⟩ := h _ _ _ e
    obtain ⟨f',z,_⟩ := h _ _ _ d
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Fits] at z
          have q := lookup (front:=true) (f:=f') (g:=next r) z.2 false (i:=j) (by omega)
          rw [beginWord,show fill false=0 from rfl,Reel.ticks,Action.rep,List.append_nil] at q
          exact fun u => tailSeparate (u.after (headAtOne s) q)
  | succ i ih =>
    obtain ⟨f,s,u⟩ := h _ _ _ e
    obtain ⟨f',z,u'⟩ := h _ _ _ d
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        cases m with
        | zero => omega
        | succ m =>
          rw [Fits] at s z
          have l := lookup (front:=true) (f:=f) (g:=next g) s.2 false (i:=i) (by omega)
          have r' := lookup (front:=true) (f:=f') (g:=next r) z.2 false (i:=j) (by omega)
          have o := u false
          have y := u' false
          rw [show width (n+1) (HiddenTile.Ivy.Fifo.table p t) false=n+1 by
            simp [width,add]] at o
          rw [show width (m+1) (HiddenTile.Ivy.Fifo.table p v) false=m+1 by
            simp [width,add]] at y
          intro w
          have c := (w.after l r').strip
          exact ih o y (j:=j) (by omega) (by omega) (by omega)
            (c.restrict (List.suffix_append _ _) (List.suffix_append _ _))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
