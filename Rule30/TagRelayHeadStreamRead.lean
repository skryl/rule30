import Rule30.TagRelayHeadStreamAlarm

/-! Fifteen control instructions have pairwise distinct samples at
the common western sensor. Even the two identity commands are
distinguished by the pin they would present on the same packet. -/
namespace Rule30.TagRelay.Head.Stream
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix (Control)
open Ivy.Fifo (Word)

abbrev Name := Fin 15
def activeCode (m : Mode) : Name := ⟨m.val,by omega⟩
def oldCode (b : Bool) : Name := if b then 14 else 13
def code (ds : Word) (k : Nat) : Name :=
  if k<3 then 12 else if k<startOf ds then oldCode (digit ds k)
  else activeCode (mode (k-startOf ds))
def command (u : Name) : Control := if l : u.val<12 then readMap ⟨u.val,l⟩
  else if u=12 then rotate else old (decide (u=14))
def viewBit (u : Name) (i : Value) := if u.val<13 then Hub.first i else decide (u=14)

variable {x z y w : Row} {i j : Value} {u v : Name} {ds es : Word} {k n : Nat}

theorem tag (ds : Word) (k : Nat) : command (code ds k)=control ds k := by
  unfold code control
  by_cases b : k<3
  · rw [if_pos b,if_pos b];rfl
  rw [if_neg b,if_neg b]
  by_cases c : k<startOf ds
  · rw [if_pos c,if_pos c]
    cases digit ds k <;> rfl
  rw [if_neg c,if_neg c,command,activeCode,dif_pos (mode (k-startOf ds)).isLt]

theorem display (g : Radix.Station.Round x i (command u) y) : run x 66987 1184=viewBit u i := by
  rw [command] at g
  rw [viewBit]
  by_cases l : u.val<12
  · rw [dif_pos l] at g
    rw [if_pos (by omega)]
    exact Head.Round.observed (p:=(active ⟨u.val,l⟩).path) (y:=y) (i:=i) g
  rw [dif_neg l] at g
  by_cases e : u=12
  · rw [if_pos e] at g
    rw [if_pos (by subst u; decide)]
    exact Toggle.Round.pin (y:=y) (o:=Hub.first) (i:=i) g
  rw [if_neg e] at g
  rw [if_neg (by exact (by decide : ∀u : Name, ¬u.val<12 → u≠12 → ¬u.val<13) u l e)]
  exact Head.Round.observed (p:=Old.path (decide (u=14))) (y:=y) (i:=i) g

private theorem unique (u v : Name)
    (e : ∀i,(command u).next i=(command v).next i)
    (h : viewBit u 0=viewBit v 0) : u=v := by
  decide +revert +kernel

theorem distinguish (g : Radix.Station.Round x i (command u) y) (h : Radix.Station.Round z j (command v) w) :
    Scope.temporal x z ↔ u=v := by
  constructor
  · intro d
    have q := d.space g h
    have b := q.predict g h 0 66987 1184 (by decide) (by decide)
    rw [display (Scope.tested _ _ _),display (Scope.tested _ _ _)] at b
    exact unique _ _ (Scope.emitted g h q) b
  rintro rfl
  exact Scope.same_time g h

def sample (x : Row) (k : Nat) (d : Name) :=
  Scope.temporal (Home.orbit x k) (Scope.reference (command d))

theorem readCommand (g : Radix.Station.Ready x (control ds) 0 i) (k : Nat) (u : Name) :
    sample x k u ↔ code ds k=u := by
  have h := (atTurn g k).round
  rw [←tag] at h
  exact distinguish h (Scope.ref _)

theorem compare (g : Radix.Station.Ready x (control ds) 0 i)
    (h : Radix.Station.Ready z (control es) 0 j) (k n : Nat) :
    Scope.temporal (Home.orbit x k) (Home.orbit z n) ↔ code ds k=code es n := by
  have a := (atTurn g k).round
  have b := (atTurn h n).round
  rw [←tag] at a b
  exact distinguish a b

theorem boundary (ds : Word) (k : Nat) : (code ds k).val<12 ↔ startOf ds≤k := by
  rw [code]
  split
  · change (12:Nat)<12 ↔ _
    unfold startOf
    omega
  split
  · have q : ∀b,(oldCode b).val≥12 := by decide
    have := q (digit ds k)
    omega
  exact iff_of_true (mode _).isLt (by omega)

theorem history (g : Radix.Station.Ready x (control ds) 0 i)
    (h : Radix.Station.Ready z (control es) 0 j)
    (d : ∀k,k≤startOf ds → Scope.temporal (Home.orbit x k) (Home.orbit z k)) : ds=es := by
  have b (k : Nat) (l : k≤startOf ds) : code ds k=code es k := (compare g h k k).mp (d k l)
  have e (k : Nat) (l : k≤startOf ds) : startOf ds≤k ↔ startOf es≤k := by
    rw [←boundary,←boundary,b k l]
  have a := (e _ (Nat.le_refl _)).mp (Nat.le_refl _)
  have z := (e _ a).mpr (Nat.le_refl _)
  have r : ds.length=es.length := by unfold startOf at *;omega
  apply List.ext_getElem r
  intro q u v
  have w := b (3+q) (by unfold startOf;omega)
  rw [code,code,if_neg (by omega),if_pos (by unfold startOf;omega),
    if_neg (by omega),if_pos (by unfold startOf;omega),digit,digit,
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,
    Option.getD_some,Option.getD_some] at w
  exact (by decide : ∀s t,oldCode s=oldCode t → s=t) _ _ w

end Rule30.TagRelay.Head.Stream
