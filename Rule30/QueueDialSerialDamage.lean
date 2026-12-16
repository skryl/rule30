import Rule30.QueueDialSerialCross

/-! The first changed ray remains the rightmost discrepancy through all later western interventions. Even cancellation of the observable bit leaves the moving parse spoiled. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 150000

open Weft (index rank tape layout row start visit place anchor launch due)
open Weft (gap enough contact cell value altered column meeting)
open Surge (cross)
open Flare.Cut (PulseAt)
open Flare.Mill (slide slideRun slideWord)


def ray (u : Pairs) (i : Nat) := whereAt u i-↑(whenAt u i)

variable (u : Pairs) (f : Nat → Bool) (j i : Nat)

theorem unedited (h : ∀k<i,f k=false) : path u f i=run (Weft.row u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [path,ih (fun k l => h k (by omega)),h i (by omega)]
    funext t
    rw [branch]
    split
    · rfl
    rw [change,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega)]

private theorem propagated {x : Row} {t s : Nat} {z : Int}
    (h : Rightmost x (run (Weft.row u) s) (z+↑s)) (e : s≤t) :
    Rightmost (run x (t-s)) (run (Weft.row u) t) (z+↑t) := by
  have r := h.after (t-s)
  rw [←run_add,Nat.add_sub_of_le e,show z+↑s+↑(t-s:Nat)=z+↑t by omega] at r
  exact r

theorem front (l : j<i) (p : ∀k<j,f k=false) (a : f j=true) (t : Nat) (v : whenAt u j≤t) :
    Rightmost (path u f i t) (run (Weft.row u) t) (ray u j+↑t) := by
  induction i generalizing t with
  | zero => omega
  | succ i ih =>
    by_cases g : i=j
    · subst i
      rw [path,unedited u f j p,branch,if_neg (by omega),a,change,if_pos rfl]
      apply propagated u _ v
      rw [ray,Int.sub_add_cancel]
      refine ⟨by simp [Flare.Copy.flip],?_⟩
      intro z k
      rw [Flare.Copy.flip,if_neg (by omega)]
    by_cases e : t<whenAt u i
    · rw [before _ _ _ _ e]
      exact ih (by omega) _ v
    rw [path,branch,if_neg e]
    apply propagated u _ (by omega)
    have r := ih (by omega) (whenAt u i) (by unfold whenAt date;omega)
    have z : whereAt u i<ray u j+↑(whenAt u i) := by unfold ray whereAt whenAt base date;omega
    rw [change]
    split
    · constructor
      · rw [Flare.Copy.flip,if_neg (by omega)]
        exact r.1
      intro y k
      rw [Flare.Copy.flip,if_neg (by omega)]
      exact r.2 _ k
    exact r

def view (u : Pairs) (f : Nat → Bool) (i n : Nat) : Row :=
  fun z => path u f i (Weft.visit u n) (z+↑(Weft.visit u n))

theorem moved (l : j<i) (p : ∀k<j,f k=false) (a : f j=true)
    (n : Nat) (v : whenAt u j≤Weft.visit u n) :
    Rightmost (view u f i n) (frame (Weft.row u) (Weft.visit u n)) (ray u j) := by
  have r := front u f j i l p a _ v
  exact ⟨r.1,fun z k => r.2 _ (by omega)⟩

private theorem reject {c : Clock} {t n k m : Nat} {x : Row} {r : Int} {v w : Word}
    (q : c.E+t=age n w) (e : Rightmost x (c.row t) r) (h : k≤n) (a : c.tap k≤r) (b : r≤c.d) :
    ¬parse c m x n v=true := by
  intro g
  have g' := (Coupler.Rank.shared q e g b
    (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decreasing (by omega : k<n+1)
  omega

theorem rejected (l : j<i) (p : ∀k<j,f k=false) (a : f j=true) (b : i≤5*u.length+1) :
    let q := Weft.layout u
    ∀n,Weft.rank u≤n → live bob (Lace.Mark.input u) n → whenAt u j≤Weft.visit u n → ∀s v,
      ¬parse q.runner s (view u f i n) n v=true := by
  intro q n h e t s v
  have z := moved u f j i l p a _ t
  rw [Weft.installed,Weft.visit,←q.active] at z
  have m : q.runner.tap (Weft.rank u)≤ray u j := by
    change Weft.tap u≤_
    have w := (size u i b).1
    rw [ray,(identity u j).1,(identity u j).2,Weft.location];omega
  have y : ray u j≤q.runner.d := by
    change _≤Lead.boundary u (Weft.station u)-↑(Weft.delay u)
    unfold ray whereAt whenAt base date Weft.launch Weft.opening Weft.anchor Lead.anchor Lead.boundary Lead.edge
    omega
  exact reject (Binary.reaches (c:=q.runner) rfl e).2.1 z h m y

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
