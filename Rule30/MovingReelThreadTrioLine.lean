import Rule30.MovingReelThreadTrioLoad

/-!
Three circulating values on the unmodified orbit. Input, dual
and output match the sites and ticks of the Drum interface.
-/
namespace Rule30.MovingReel.ThreadTrio
open ForwardLoom.Braid (view view_run)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def position (k : Nat) : Int := -18*↑k
def block (z : Row) (k : Nat) := view (run z (39*k)) (position k)
def atSlot (s : Slot) : Nat → Slot
  | 0 => s
  | n+1 => rotate (atSlot s n)

def stage (z : Row) := view (run z 35) 29
def ready (s : Slot) := stage (installed (decode s))

theorem periodic :
    ∃s r : Nat,0<r ∧ s+r≤2^78 ∧
      ∀v j,j≤(-59:Int)-s → seed v (j-r)=seed v j := by
  let a : Slot := (false,false,false)
  have k := check a
  rw [show 9=8+1 by decide,trace,Bool.and_eq_true] at k
  have h := (load k.1 (westSeed a) (dataSeed a)).1
  have f := determines (r:=seed a) (a:= -59) (d:=57) (by decide)
    (t:=39) (s:=0) (by decide) (by
      intro i l
      have v := h (i+57) (by omega)
      rw [view,show (-18:Int)+(i+57)=i+39 by omega] at v
      rw [right,right,run,Int.natCast_zero,Int.add_zero]
      change run (seed a) 39 (i+39)=seed a (i+57)
      rw [v,seed,if_pos (by omega)])
  obtain ⟨s,r,p,q,g⟩ := f.repeats
  refine ⟨s,r,p,q,fun v j l=>?_⟩
  rw [independent v a _ (by omega) (by omega) (by omega),
    independent v a j (by omega) (by omega) (by omega),g j l]

theorem base (s : Slot) : ready s=view (run (seed (decode s)) 386) (-133) := by
  funext j
  rw [ready,stage,installed,view_run,view,view,view,←run_add,
    show (-162:Int)+(29+j)= -133+j by omega]

theorem triple (s : Slot) (j : Nat) : atSlot s (3*j)=s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,atSlot,atSlot,atSlot,ih,lap]

theorem motion (z : Row) (n : Nat) : block z (n+1)=after (block z n) false := by
  funext j
  rw [after,normal,block,block,view_run,view,view,view,Nat.mul_succ,←run_add]
  congr 1;unfold position;omega

theorem first (z : Row) : block z 0=z := by funext j;simp [block,position,view,run]

variable {z : Row} {s : Slot}

theorem Live.recur (h : Live z s 53) (n : Nat) : Live (block z n) (atSlot s n) 53 := by
  induction n with
  | zero => rw [first];exact h
  | succ n ih => rw [motion,atSlot];exact (ih.along .full).1

theorem Live.front (h : Live z s 53) :
    stage z (-1)=s.1 ∧ run (stage z) 7 0=(!s.1) ∧ run (stage z) 8 (-1)=s.1 := by
  have e : evolve z false 35 28=s.1 := (h.along .full).2.1
  have h' := (h.along .full).1
  have f : evolve (after z false) false 3 47=(!s.1) := (h'.along .full).2.2.1 (by decide)
  have g : evolve (after z false) false 4 46=s.1 := (h'.along .full).2.2.2 (by decide)
  rw [normal] at e
  rw [after,normal,normal,view_run,view,←run_add] at f g
  rw [stage,view_run,view_run,view,view,view,←run_add,←run_add]
  exact ⟨e,f,g⟩

theorem stageBlock (z : Row) (n : Nat) : stage (block z n)=block (stage z) n := by
  funext j
  rw [stage,block,block,stage,view_run,view_run,view,view,view,view,←run_add,←run_add,
    Nat.add_comm 35,show position n+(29+j)=29+(position n+j) by omega]

theorem startRow (s : Slot) : Live (installed (decode s)) s 53 := by
  have h := initial (decode s)
  rw [backward] at h
  exact h

theorem ports (s : Slot) (n : Nat) :
    run (ready s) (39*n) (position n-1)=(atSlot s n).1 ∧
    run (ready s) (39*n+7) (position n)=(!(atSlot s n).1) ∧
    run (ready s) (39*n+8) (position n-1)=(atSlot s n).1 := by
  have h := ((startRow s).recur n).front
  rw [stageBlock,block,view_run,view_run,view,view,view,←run_add,←run_add,Int.add_zero] at h
  exact h

theorem orbit (s : Slot) (n : Nat) :
    run (seed (decode s)) (386+39*n) (-134-18*(n:Int))=(atSlot s n).1 ∧
    run (seed (decode s)) (393+39*n) (-133-18*(n:Int))=(!(atSlot s n).1) ∧
    run (seed (decode s)) (394+39*n) (-134-18*(n:Int))=(atSlot s n).1 := by
  have h := ports s n
  rw [base,view_run,view_run,view_run,view,view,view,←run_add,←run_add,←run_add,
    show (-133:Int)+(position n-1)= -134-18*(n:Int) by unfold position;omega,
    show (-133:Int)+position n= -133-18*(n:Int) by unfold position;omega,
    show 386+(39*n+7)=393+39*n by omega,show 386+(39*n+8)=394+39*n by omega] at h
  exact h

end Rule30.MovingReel.ThreadTrio
