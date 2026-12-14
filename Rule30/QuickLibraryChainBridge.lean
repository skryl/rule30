import Rule30.QuickLibraryChainCarry

/-!
Start a chain directly at a generated bit of the moving pair reader.
Each visit writes the exact source bit of a new chain. The next
visit reloads that same value. These trajectories all belong to
the original finite-patch orbit.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

def tap (n k t i : Nat) : Stage := ⟨32+274*n,Braid.time k+t+i+1⟩

variable {x : Row} {s : Tape} {a : Bool} {n k t : Nat} {r : Int} {d : Drive}

theorem connection (h : Site x s a n k r t d) (g : Levels x) :
    ∃ i<interval n,
      let c := tap n k t i
      c.input x=r ∧
      ∀ m,
        let b := visit n m+Braid.time k+t+i
        Relay x (interval n) r b ∧
        c.load m=b+1 ∧
        c.read x m=moving x (b+1) r ∧
        moving x (b+interval n) r=c.read x m := by
  obtain ⟨i,lt,u⟩ := h.relay
  have e : (tap n k t i).input x=r := Rightmost.unique (g _) h.pulse
  refine ⟨i,lt,e,?_⟩
  intro m
  let b := visit n m+Braid.time k+t+i
  have y : (tap n k t i).load m=b+1 := by
    change m*interval n+(Braid.time k+t+i+1)=b+1
    unfold b visit
    omega
  have z : (tap n k t i).read x m=moving x (b+1) r := by
    rw [Stage.read,e,y]
  exact ⟨u m,y,z,(u m).reload.trans z.symm⟩

theorem unbounded (a : Bool) (u : List Record) (n : Nat) (le : u.length≤n) :
    let x := Braid.machine.row (Braid.encode a u)
    Levels x ∧ ∃ k r t d i,
      Site x (Braid.pad u) a n k r t d ∧ i<interval n ∧ r< -274*↑n ∧
      ∀ m,
        let b := visit n m+Braid.time k+t+i
        let v : Visit := ⟨tap n k t i,m⟩
        v.launch=b+1 ∧ v.address x=moving x (b+1) r ∧
        moving x (b+interval n) r=v.address x ∧
        ∀ j, (v.path x j).stage.input x≤r-↑j ∧
          v.launch+j≤(v.path x j).launch := by
  have g : Levels (Braid.machine.row (Braid.encode a u)) := by
    rw [Braid.encoded]
    exact levels _ _
  obtain ⟨k,r,t,d,h⟩ := Braid.depth a u le
  obtain ⟨i,lt,e,y⟩ := connection h g
  refine ⟨g,k,r,t,d,i,h,lt,h.far,?_⟩
  intro m
  refine ⟨(y m).2.1,(y m).2.2.1,(y m).2.2.2,?_⟩
  intro j
  let v : Visit := ⟨tap n k t i,m⟩
  have z := v.unbounded g j
  have q : v.stage.input (Braid.machine.row (Braid.encode a u))=r := e
  rw [q] at z
  exact ⟨z,v.later g j⟩

end Rule30.Quick.Seven.Library.Chain
