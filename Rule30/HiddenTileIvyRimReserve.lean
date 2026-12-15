import Rule30.HiddenTileIvyRimLater

/-! The same periodic program and the same finite-patch geometry
support a halted run and perpetual oscillation. At every copy,
changing exactly the right neighbor drops one reserve item.
Arbitrarily many actual singleton writes can intervene before
the empty tape reaches the clock. -/
namespace Rule30.HiddenTile.Ivy.Rim.Reserve
open Willow (Slot older newer)
open Twig (state input Raw)
open Fifo (feed line tape table Word Fits Unary Ended rest)
open Fifo.Reserve (program rule long longUnary short shortUnary single full copy future)

def endAt (n k : Nat) := k+1+(n-k%(n+2))
def spare (n k : Nat) := decide (k%(n+2)≠n+1)

variable {x : Row} {k n : Nat}

theorem continuing (g : Loaded x (program n) [true,true]) :
    Cyclic (run x) 0 (period*(n+2)) := g.forever (longUnary n) (Fifo.Reserve.runs n)

theorem terminal (g : Loaded x (program n) [true]) :
    Break (run x) (feed (program n)) (n+1) := g.halts (shortUnary n) (Fifo.Reserve.dies n)

theorem touches (g : Loaded x (program n) [true,true]) (k : Nat) :
    Presence (run x) k (spare n k) := by
  apply g.touch (longUnary n).fits
  rw [long,full,spare]
  split <;> simp_all

theorem waiting (g : Loaded x (program n) [true]) (a : k≤n) :
    Presence (run x) k false := by
  apply g.touch (shortUnary n).fits
  rw [short,single,if_pos a]
  rfl

theorem phase (a : k%(n+2)≤n) :
    state (feed (program n)) 0 (input [true,true]) k=3 := by
  rw [Fifo.stateAt (longUnary n).fits,long,full,if_neg (by omega)]
  rfl

theorem released (a : k%(n+2)≤n) (u : Nat) :
    state (feed (program n)) (k+1) (feed (program n) k 2) u=
      if u<n-k%(n+2) then 2 else 0 := by
  by_cases d : k%(n+2)<n
  · have e : feed (program n) k 2=input [true] := by
      rw [feed,rule,if_pos d]
      rfl
    have h := future d u
    rw [Fifo.revised,copy d] at h
    change rest (program n) (k+1) [true] u=_ at h
    rw [e,Fifo.rest.state (Fifo.Reserve.guarded n) (by rfl) (by decide),h,single]
    by_cases w : u<n-k%(n+2)
    · rw [if_pos (by omega),if_pos w];rfl
    rw [if_neg (by omega),if_neg w];rfl
  have e : feed (program n) k 2=input [] := by
    rw [feed,rule,if_neg d,if_pos (by omega)]
    rfl
  rw [e,Fifo.rest.state (Fifo.Reserve.guarded n) (by rfl) (by decide),
    Fifo.rest.empty,if_neg (by omega)]
  rfl

theorem switched (g : Loaded x (program n) [true,true]) (a : k%(n+2)≤n) :
    Break (drop x k) (feed (program n)) (endAt n k) ∧
    ∀u,queue (drop x k) (k+1+u)=(if u<n-k%(n+2) then [true] else []) ∧
      Raw (Twig.read (block (drop x k (period*(k+1+u))))) (decide (u<n-k%(n+2))) := by
  constructor
  · refine Ready.later g ?_ (phase a) ?_ ?_
    · intro u _
      exact occupied (longUnary n) (fun q => Fifo.Reserve.runs n ⟨u,q⟩)
    · intro u h
      rw [released a,if_pos h];rfl
    rw [released a,if_neg (by omega)];rfl
  intro u
  have r := Twig.raw (aligned (Ready.replay g (phase a) u)).ready.window
  rw [queue,Ready.cellsAfter g (phase a),released a]
  rw [released a] at r
  split
  · rename_i l
    rw [decide_eq_true l]
    rw [if_pos l] at r
    exact ⟨rfl,r⟩
  rename_i l
  rw [decide_eq_false l]
  rw [if_neg l] at r
  exact ⟨rfl,r⟩

theorem last (g : Loaded x (program n) [true,true]) (a : k%(n+2)=n+1) :
    Presence (run x) k false ∧ Presence (run x) (k+1) true := by
  have m : (k+1)%(n+2)=0 := by
    rw [←Nat.mod_add_mod k (n+2) 1,a,show n+1+1=n+2 by omega,Nat.mod_self]
  have p := touches g k
  have q := touches g (k+1)
  rw [spare,decide_eq_false (by omega)] at p
  rw [spare,decide_eq_true (by omega)] at q
  exact ⟨p,q⟩

end Rule30.HiddenTile.Ivy.Rim.Reserve
