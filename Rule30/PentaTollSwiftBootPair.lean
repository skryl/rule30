import Rule30.PentaTollSwiftHoldPair

/-! Boot supplies a prescribed bit on any chosen group. The
preceding slot uses the protected return, with one of the two
possible values hardwired in its packet map. All other fresh
groups use the ordinary site-220 pickup. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Five (Held)
open Chart (Pair Label)
open Routing.Op (Pins)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

abbrev Menu := Nat → Option Bool

def openGroup (s : Menu) (j : Nat) := fresh j && (s (j/3)).isNone
def take (s : Menu) (j : Nat) := openGroup s (j+1)
def face (p : Program) (s : Menu) (j : Nat) := entry (openGroup s j) (p j).mode
def lead (p : Program) (s : Menu) (j : Nat) := first (openGroup s j) (p j).mode

def dest (p : Program) (s : Menu) (j : Nat) (a : Pair) :=
  if take s j then Eye.launchState ((p j).next a)
  else face p s (j+1) ((p j).next a,(s ((j+1)/3)).getD a.2)

def last (p : Program) (s : Menu) (j : Nat) := (p j).mode.second.slot (dest p s j)
def mid (p : Program) (s : Menu) (j : Nat) (y : Row) :=
  (last p s j).load (gate (if take s j then Eye.flight y else Toll.flight y))
def load (p : Program) (s : Menu) (j : Nat) (y : Row) :=
  (lead p s j).load (gate (Toll.flight (mid p s j y)))
def update (x : Row) (p : Program) (s : Menu) (j : Nat) (a : Pair) : Pair :=
  ((p j).next a,if take s j then new x else (s ((j+1)/3)).getD a.2)

variable {p : Program} {s : Menu} {j n : Nat} {x y : Row} {a : Pair}

theorem closed (p : Program) (s : Menu) (j : Nat) (a : Pair) : dest p s j a≠2 := by
  rw [dest]
  split
  · exact (show ∀q,Eye.launchState q≠2 by decide) _
  rename_i l
  rw [face,show openGroup s (j+1)=false from Bool.eq_false_iff.mpr l]
  exact quiet _ _

theorem same (p : Program) (s : Menu) (j : Nat) (g : Pins x n y) :
    Pins (load p s j x) (length+n) (load p s j y) := by
  have h : Pins (mid p s j x) (69537+n) (mid p s j y) := by
    rw [mid,mid]
    split
    · rw [show 69537+n=14912+(98+(54527+n)) by omega]
      exact (last p s j).guard (gatePins (Eye.guard g))
    exact Toll.same _ g
  rw [show length+n=69537+(69537+n) by unfold length;omega]
  exact Toll.same _ h

theorem landing (h : Held x (mid p s j y) ((p j).mode.second.addr a)) :
    Eye.Takes (drift x 10270 (-4740)) y (dest p s j a) ∧
    Held (run x period) y (face p s (j+1) ((p j).next a,
      if take s j then Eye.channel x else (s ((j+1)/3)).getD a.2)) := by
  have b : Carries (last p s j) ((p j).mode.second.addr a) (dest p s j a) :=
    (p j).mode.second.carries (dest p s j) a
  by_cases l : take s j=true
  · rw [mid,if_pos l] at h
    have w := b (y:=gate (Eye.flight y)) h
    rw [dest,if_pos l] at w
    have z := egress (y:=Eye.flight y) w
    rw [more] at z
    rw [dest,if_pos l,if_pos l,face,show openGroup s (j+1)=true from l,cold]
    refine ⟨.inr ⟨(p j).next a,rfl,z⟩,?_⟩
    dsimp only
    exact Eye.arrival (x:=x) (y:=y) (q:=(p j).next a) z
  rw [mid,if_neg l] at h
  have f := b.round h
  rw [dest,if_neg l] at f
  rw [if_neg l]
  exact ⟨.inl (b.launch h),f⟩

structure Effect (x y : Row) (p : Program) (s : Menu) (j : Nat) (a : Pair) : Prop where
  output : lights x=(p j).act.bits ((p j).admit a)
  launch : Eye.Takes (drift x 10270 (-4740)) (mid p s j y) ((p j).mode.second.addr a)
  landing : Eye.Takes (drift (run x period) 10270 (-4740)) y (dest p s j a)
  restored : Held (run x length) y (face p s (j+1) (update x p s j a))

theorem effect (h : Held x (load p s j y) (face p s j a)) : Effect x y p s j a := by
  have w : Carries (lead p s j) (face p s j a) ((p j).mode.second.addr a) :=
    carries _ _ _
  have b : Held (run x period) (mid p s j y) ((p j).mode.second.addr a) := w.round h
  have f := lamps (openGroup s j) (p j).mode a (y:=gate (Toll.flight (mid p s j y))) h
  have r := Key.lamps (k:=(p j).mode.second) (d:=dest p s j) (p:=a)
    (y:=gate (if take s j then Eye.flight y else Toll.flight y)) b
  obtain ⟨u,g⟩ := landing (p:=p) (s:=s) (j:=j) (a:=a) b
  rw [Eye.channel,←run_add,←run_add] at g
  refine ⟨?_,.inl (w.launch h),u,g⟩
  rw [←(p j).output a,lights,Kind.bits,show 69545=period+8 by decide,run_add,f.1,f.2,r.2]

end Rule30.Penta.Toll.Swift.Hold.Boot
