import Rule30.BobbinLogicReturnComplexityBinary

/-! Explicit initial words without a grammar. Each physical input
position is fixed or copies exactly one uncomplemented variable. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Rows
open Action (act inv rep)
open Branch (Same sameValid)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

inductive Pin where
  | fixed : Bool → Pin
  | input : Nat → Pin

abbrev Inputs := Nat → Bool
abbrev Sheet := List (Digit × Pin)

def value (a : Inputs) : Pin → Bool
  | .fixed b => b
  | .input j => a j

def signalCell (a : Inputs) (s : Digit × Pin) : Tape :=
  if value a s.2 then [s.1] else []
def panel (s : Digit × Pin) : List Pin :=
  (Gate.slot s.1).map fun b => if b then s.2 else .fixed false
def codes (u : Sheet) (a : Inputs) := u.flatMap (signalCell a)
def wire (u : Sheet) := u.flatMap panel
def load (u : Sheet) (a : Inputs) := (wire u).map (value a)

theorem wire_length (u : Sheet) : (wire u).length = 5*u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [wire,List.flatMap_cons,List.length_append,←wire,ih,panel,List.length_map,
      show (Gate.slot x.1).length=5 by rfl,List.length_cons]
    omega

theorem codes_add (u v : Sheet) (a : Inputs) :
    codes (u++v) a=codes u a++codes v a := List.flatMap_append

theorem install (u : Sheet) (a : Inputs) : scan 0 (load u a)=⟨0,codes u a⟩ := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have g : scan 0 ((panel x).map (value a))=⟨0,signalCell a x⟩ := by
      rw [panel,List.map_map,signalCell]
      by_cases h : value a x.2=true
      · rw [if_pos h]
        have f : (value a ∘ fun b => if b then x.2 else Pin.fixed false)=
            (id : Bool → Bool) := by
          funext b
          cases b
          · rfl
          exact h
        rw [f,List.map_id]
        exact Gate.slot.scanAt _
      rw [if_neg h]
      have f : (value a ∘ fun b => if b then x.2 else Pin.fixed false)=
          (fun _ : Bool => false) := by
        funext b
        cases b
        · rfl
        exact Bool.eq_false_iff.mpr h
      rw [f]
      rfl
    rw [load,wire,List.flatMap_cons,List.map_append,←wire,←load,scan.append,g]
    change pre _ (scan 0 (load xs a))=_
    rw [ih]; unfold codes; rw [List.flatMap_cons]
    rfl

structure Pair where
  go : Sheet
  back : Sheet

def Pair.flip (p : Pair) := Pair.mk p.back p.go
def Pair.link (p q : Pair) := Pair.mk (p.go++q.go) (q.back++p.back)
def Pair.bracket (p q : Pair) := ((p.link q).link p.flip).link q.flip
def Pair.fw (p : Pair) (a : Inputs) := codes p.go a
def Pair.bw (p : Pair) (a : Inputs) := codes p.back a
def Pair.OK (p : Pair) (h : Nat) (a : Inputs) :=
  Same h (p.fw a++p.bw a) []

def bank (b : Pin) (u : Tape) : Sheet := u.map fun d => (d,b)
def atom (h : Nat) (b : Pin) (u : Tape) : Pair :=
  ⟨bank b u,bank b (inv h u)⟩

theorem bank_ok (a : Inputs) (b : Pin) (u : Tape) :
    codes (bank b u) a=if value a b then u else [] := by
  induction u with
  | nil => simp [bank,codes]
  | cons d u ih =>
    rw [bank,List.map_cons,codes,List.flatMap_cons,←bank,←codes,ih,signalCell]
    cases g : value a b <;> simp [g]

variable {h k : Nat} {a : Inputs} {p q : Pair}

theorem atom_ok (h : Nat) (a : Inputs) (b : Pin) (u : Tape) :
    (atom h b u).OK h a := by
  rw [Pair.OK,Pair.fw,Pair.bw,atom,bank_ok,bank_ok]
  cases value a b
  · exact (sameValid h).refl []
  exact (sameValid h).erase _

theorem Pair.OK.short (f : p.OK h a) (l : k ≤ h) : p.OK k a := by
  induction l with
  | refl => exact f
  | step _ ih => exact ih (Branch.Same.drop f)

theorem Pair.OK.undo (f : p.OK h a) : Same h (inv h (p.fw a)) (p.bw a) :=
  (sameValid h).unique f

theorem Pair.OK.flip (f : p.OK h a) : p.flip.OK h a := by
  have s := sameValid h
  exact s.trans (s.right (s.sym f.undo) _) (s.remove _)

theorem Pair.OK.link (f : p.OK h a) (g : q.OK h a) : (p.link q).OK h a := by
  have s := sameValid h
  change Same h (codes (p.go++q.go) a ++ codes (q.back++p.back) a) []
  rw [codes_add,codes_add]
  apply s.trans _ f
  simpa only [fw,bw,List.append_assoc] using s.cut g (p.fw a) (p.bw a)

theorem Pair.OK.bracket (f : p.OK h a) (g : q.OK h a) : (p.bracket q).OK h a :=
  ((f.link g).link f.flip).link g.flip

theorem Pair.link_fw (p q : Pair) (a : Inputs) :
    (p.link q).fw a=p.fw a++q.fw a := codes_add _ _ _

theorem Pair.OK.same {u v : Tape} (f : p.OK h a) (g : q.OK h a)
    (x : Same h u (p.fw a)) (y : Same h v (q.fw a)) :
    Same h (Branch.comm h u v) ((p.bracket q).fw a) := by
  have s := sameValid h
  rw [Pair.bracket,link_fw,link_fw,link_fw]
  exact s.both (s.both (s.both x y) (s.trans (s.reverse x) f.undo))
    (s.trans (s.reverse y) g.undo)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Rows
