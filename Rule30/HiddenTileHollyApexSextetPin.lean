import Rule30.HiddenTileHollyApexSextetPinCode

/-! At tick 1282 the unedited six-bit circuit reaches a receiver
whose decision is the one physical cell at site 245. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet.Pin
open HiddenTile
open HiddenTile.Holly.Home.Four (Nibble Store)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Plan.Packed (join bit join_left join_right)
open Rule30.Packet (Has)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def snapshot (r : Row) (v : Six) := run (board r v) 1282
def armed (x : Row) (i : Context) (b : Bool) :=
  Stored (view x 235) (port (Lift.supply chain)) 11 (code i b)
def set (x : Row) (b : Bool) : Row := fun j => if j=245 then b else x j

theorem low (r : Row) (v : Six) :
    Has (view (snapshot r v) 235) (-191) 202
      (join 1 191 face (code (context v) (marked v))) := by
  have h := placed (t:=1408) (w:=1894) (z:=patch) (c:=edges)
    (y:=Lift.supply chain) (staged r v)
  have d := (h.after (m:=202) 1282 (by decide)).replace (Nat.le_refl _) (delivered v)
  intro j l
  rw [d j l,view,snapshot,board,Fir.view_run,view,
    show (-656:Int)+(235+(-191+↑j))= -↑(1894:Nat)+↑(1282:Nat)+↑j by omega]

variable {x y : Row} {i : Context} {b : Bool}

theorem recover (u : Has x (-191) 202 (join 1 191 face (code i b)))
    (h : Store (view (run x 126) (-65)) y (phase b)) :
    Stored x (port y) 11 (code i b) := by
  let z : Row := fun j => if j< -191 then port y j else x j
  have g : Stored z (port y) 11 (code i b) := by
    constructor
    · intro j l
      by_cases a : j< -191
      · exact if_pos a
      have k := u (j+191).toNat (by omega)
      have e := join_left (L:=1) (x:=face) (y:=code i b) (n:=191) (j:=0)
        (i:=(j+191).toNat) (by decide) (by omega)
      simp only [bit,Nat.one_mul,Nat.add_zero] at e
      rw [e,show (-191:Int)+↑(j+191).toNat=j by omega] at k
      dsimp only [z]
      rw [if_neg a,port,Direct.install,if_neg (by omega)]
      exact k.symm
    intro j l
    have k := u (191+j) (by omega)
    have e := join_right (L:=1) (x:=face) (y:=code i b) (n:=191) (j:=0)
      (i:=191+j) (by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel_left] at e
    rw [e,show (-191:Int)+↑(191+j)=(0:Int)+↑j by omega] at k
    dsimp only [z]
    rw [if_neg (by omega)]
    exact k
  have t := transfer g
  have eq : x=z := by
    funext j
    by_cases l : j< -191
    · apply Beacon.rewind (t:=126) (a:=j) (b:=-191) _ _ j (by omega) (by omega)
      · intro s p _
        exact (if_neg (by omega : ¬s< -191)).symm
      intro s _ p
      have w := (h.base (s+191) (by omega)).trans (t.base (s+191) (by omega)).symm
      rw [view,view,show (-65:Int)+(s+191)=s+↑(126:Nat) by omega] at w
      exact w
    exact (if_neg l).symm
  rw [eq]
  exact g

theorem generated (r : Row) (v : Six) : armed (snapshot r v) (context v) (marked v) := by
  apply recover (low r v)
  have g := (ready r v).2
  have e : view (run (view (snapshot r v) 235) 126) (-65)=
      view (run (board r v) 1408) 170 := by
    funext j
    rw [snapshot,Fir.view_run,←run_add,view,view,view,
      show (235:Int)+(-65+j)=170+j by omega]
  rw [e]
  exact g

theorem site (g : armed x i b) : x 245=b := by
  have h := g.word 10 (by decide)
  rw [view] at h
  exact h.symm.trans ((by decide +kernel : ∀a : Context,∀p,(code a p).testBit 10=p) i b)

theorem oneSite (g : armed x i b) (p : Bool) : armed (set x p) i p := by
  constructor
  · intro j l
    rw [view,set,if_neg (by omega)]
    exact g.base _ l
  intro j l
  rw [view,set]
  split
  · rw [show j=10 by omega]
    exact (by decide +kernel : ∀a : Context,∀q,(code a q).testBit 10=q) i p
  have h : ∀a : Context,∀q s,∀k : Fin 10,
      (code a q).testBit k.val=(code a s).testBit k.val := by decide +kernel
  exact (h i p b ⟨j,by omega⟩).trans (g.word j l)

theorem actual (r : Row) (v : Six) :
    snapshot r v 245=true ↔ ∃k,atPop v k=[] := by
  rw [site (generated _ _),exact]

end Rule30.TagRelay.Apex.Bank.Sextet.Pin
