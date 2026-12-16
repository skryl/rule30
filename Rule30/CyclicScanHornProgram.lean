import Rule30.CyclicScanHornPlan

/-! Four ordinary Nine returns per four-bit source visit. One ultimately periodic west supports all four source inputs, all visits and the common sensor. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def feed (p q : Nat) : Feed := fun k => command (stage p q (k/4)) (k%4)
def Ready (x : Row) (p q : Nat) (a b : Bool) := Aligned x (feed p q) 0 (initial a b)
def row (p q : Nat) (a b : Bool) := place (supply (feed p q) 0) (initial a b)
def tick (j : Nat) := 49148*j

theorem ready (p q : Nat) (a b : Bool) : Ready (row p q a b) p q a b :=
  Home.Nine.initial _ _ _

theorem lookup (p q j r : Nat) (l : r<4) :
    feed p q (4*j+r)=command (stage p q j) r := by
  rw [feed,show (4*j+r)/4=j by omega,show (4*j+r)%4=r by omega]

theorem probe (p q j : Nat) : feed p q (4*j)=opcode 5 := lookup p q j 0 (by decide)

theorem following (p q j : Nat) (s : Phase) :
    state (feed p q) (4*j) s 4=applyMove (stage p q j) s := by
  rw [state,state,state,state,state,lookup _ _ _ _ (by decide),lookup _ _ _ _ (by decide),
    lookup _ _ _ _ (by decide),lookup _ _ _ _ (by decide)]
  rfl

theorem programStep (p q : Nat) (a b : Bool) (j : Nat) :
    state (feed p q) 0 (initial a b) (4*j)=label p q a b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,Program.combine,Nat.zero_add,following,ih,next]

theorem repeats (p q : Nat) : Repeats (feed p q) (4*late p q) 4 := by
  refine ⟨by decide,fun k l => ?_⟩
  have g (i : Nat) (t : late p q≤i) : stage p q i=.loop := by
    have u := dates p q
    rw [stage,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
  rw [feed,feed,Nat.add_mod_right,g _ (by omega),g _ (by omega)]

theorem common (p q : Nat) :
    ∃e : Encoding,∀a b : Bool, Ready (e.row (List.replicate (initial a b).val false)) p q a b := by
  obtain ⟨u,d,l,_,h⟩ := recurring (repeats p q)
  refine ⟨install (feed p q) u d l,fun a b => ?_⟩
  have g := h (List.replicate (initial a b).val false)
  rwa [reads] at g

variable {x : Row} {p q : Nat} {a b : Bool}

theorem Ready.here (g : Ready x p q a b) (j : Nat) :
    Aligned (run x (tick j)) (feed p q) (4*j) (label p q a b j) := by
  have h := Aligned.after g (4*j)
  rw [Nat.zero_add,programStep,orbit,show period*(4*j)=tick j by unfold period tick;omega] at h
  exact h

theorem Ready.read (g : Ready x p q a b) (j : Nat) (s : Phase) :
    shows (run x (tick j)) s ↔ s=label p q a b j := observed (g.here j) _

end Rule30.CyclicScan.Horn
