import Rule30.ForwardLoomRetryDelay

/-! A one-cell erasure of the first high of 0110. The altered word
rejoins an ordinary phase after exactly three 13-tick commands.
The check is insensitive to every cell above the required nine. -/
namespace Rule30.ForwardLoom.Retry
open HiddenTile
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Bud (Stored check)
open Recurrent (frame)
open Fir (view)
open Bobbin (clear)

variable {x y : Row}

theorem damage (g : Held x y 4) :
    x 5=true ∧ (∀j,j≠5 → clear x j=x j) ∧ Stored (clear x) y 9 320 := by
  refine ⟨(g.word 5 (by decide)).symm,fun j l => if_neg l,?_,?_⟩
  · intro j l
    rw [clear,if_neg (by omega),g.base _ l]
  intro j l
  have e : ∀r : Fin 9,(320:Nat).testBit r.val=
      (if (0:Int)+↑r.val=5 then false else (data 4).testBit r.val) := by decide
  rw [clear,e ⟨j,l⟩,g.word j l]

private theorem thrice {f : Nat → Bool} {n : Nat} (h : [n].all f=true) :
    [n,n,n].all f=true := by
  simpa only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_self] using h

private theorem rotate : [327684,327684,327684].all guard=true := by
  have h := safe 0
  rw [show cmds 0=[327684] by rfl] at h
  exact thrice h


theorem scrubbed (g : Held x (turn (opcode 5) y) 4) :
    Held (frame (clear x) 3) (load [0,0] (issue false 1031 y)) 4 := by
  have expand (z : Row) : load [0,0,0,0,0] z=batch [327684,327684,327684] (load [0,0] z) := by
    simp only [load,show cmds 0=[327684] by rfl,batch]
  rw [turn,show (opcode 5).pre=[0,0,0,0,0] by rfl,show (opcode 5).post=[] by rfl,
      show (opcode 5).alt=false by rfl,show load [] y=y by rfl,expand] at g
  have h := (damage g).2.2
  have q : check (width 4) (data 4) [327684,327684,327684]
      [(12,"33313"),(11,"33313"),(14,"33313")] 9 320=true := by decide +kernel
  have b := route (x:=clear x) (y:=load [0,0] (issue false 1031 y))
      (n:=9) (a:=320) (w:=width 4) (b:=data 4)
      (qs:=[327684,327684,327684]) (ps:=[(12,"33313"),(11,"33313"),(14,"33313")]) rotate h q
  rw [show ([327684,327684,327684] : List Nat).length=3 by rfl] at b
  exact b

theorem diverted (g : Held x (turn (opcode 5) y) 4) :
    Flight false (frame (clear x) 5) 1031 6 y := by
  have h := Held.step (a:=[0,0]) (scrubbed g)
  rw [←Recurrent.frame_add] at h
  exact ⟨by decide,h⟩

theorem recoded (g : Held x (turn (opcode 5) y) 4) :
    Held (run (clear x) period) y (effect (opcode 5) 1) := by
  have h := (diverted g).read
  change Held (view (run (frame (clear x) 5) 12222) 30) y (effect (opcode 5) 1) at h
  have e : frame (clear x) 5=view (run (clear x) 65) (-30) := by
    funext j
    rw [frame,view]
    congr 1 <;> omega
  have u : view (run (frame (clear x) 5) 12222) 30=run (clear x) period := by
    funext j
    rw [e,Fir.view_run,←run_add,view,view]
    unfold period
    congr 1 <;> omega
  rwa [u] at h

end Rule30.ForwardLoom.Retry
