import Rule30.ForwardLoomPlaitVeto

/-! Check the operand-level substitution directly. The writer
and judge are fixed on all ordinary groups. Neither command
contains either generated residue or their equality. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly.Home.Nine
open Bobbin.Fifo (send)
open Bobbin.Fifo.Depth (liftOne)

def path (w : List Bool) := (List.range 6).filterMap (digit w)

theorem preserved (i k : Nat) : path (raw i k)=raw i k := by
  rw [parts,group]
  split
  · rfl
  cases label i k <;> rfl

theorem ordinary (i k : Nat) : raw (i+1) k=liftOne (label (i+1) k) := by
  rw [parts,group,if_neg]
  rintro ⟨rfl,e⟩
  obtain ⟨w,h⟩ := first i
  rw [label,labels,h] at e
  contradiction

theorem keysFixed (i j k n : Nat) (l : k<n) :
    plan (i+1) (j+1) n (13*k+3)=.write ∧
    plan (i+1) (j+1) n (13*k+9)=.judge := by
  rw [leftOnly _ _ l (by decide),rightOnly _ _ l (show 3<6 by decide),ordinary,ordinary]
  cases label (i+1) k <;> cases label (j+1) k <;> exact ⟨rfl,rfl⟩

variable {i j n k : Nat} {x : Row}

theorem Loaded.issued (g : Loaded x (i+1) (j+1) n) (l : k<n)
    (e : intact (i+1) (j+1) k=true) :
    send 0 (Bobbin.Fifo.Depth.digits (raw (i+1) k))=⟨0,[value (sample x k 9 7)]⟩ ∧
    send 0 (Bobbin.Fifo.Depth.digits (raw (j+1) k))=⟨0,[value (sample x k 9 4)]⟩ := by
  have p := g.pivots l e
  have h (b : Bool) : send 0 (Bobbin.Fifo.Depth.digits (liftOne b))=⟨0,[value b]⟩ := by
    cases b <;> rfl
  rw [ordinary,ordinary,p.2.2.2,g.leftBit l e]
  exact ⟨h _,by change _=Bobbin.Fifo.State.mk 0 [value (rightBit x k)];rw [p.2.2.1,h]⟩

theorem Loaded.unequal (g : Loaded x (i+1) (j+1) n) (l : k<n)
    (e : intact (i+1) (j+1) k=true) :
    shows (sample x k 10) 6 ↔ sample x k 9 7≠sample x k 9 4 := by
  have u := Ready.after g (13*k+9+1)
  rw [eval,(keysFixed _ _ _ _ l).2,Plait.window _ _ l (by decide),scan _ _ (by omega),
    e,show start true=3 by rfl,atJudge,header,judge,
    show 13*k+9+1=13*k+10 by omega] at u
  have h := g.pivots l e
  rw [sample,observed u,h.2.2.2]
  change _ ↔ Plait.leftBit x k≠rightBit x k
  rw [g.leftBit l e,h.2.2.1]
  cases label (i+1) k <;> cases label (j+1) k <;> decide

end Rule30.ForwardLoom.Plait
