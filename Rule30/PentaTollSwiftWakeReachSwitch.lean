import Rule30.PentaTollSwiftWakeReachAlarm

/-!
A real report interruption and the entire register. The gate uses
the same three fixed cells relative to the clock, regardless of
input, register size and date. Both alarm modes have full capacity
for additional bits. In a separate diagnostic, a single generated
bit on the marker-only trajectory controls the entire future alarm
and every deeper slot.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
set_option Elab.async false
set_option maxHeartbeats 2100000

def source (m : Nat) := 8*m+1
def branch (x : Row) (j : Nat) := flip (run x (j+2)) j
def input (c : Bool) (w : List Bool) := row (false::false::c::w)

variable {x y : Row} {c : Bool}

theorem payload (c : Bool) (n j : Nat) (f : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧ ∀ k,k<n → read (input c w) j (k+3)=f k := by
  obtain ⟨v,l,g⟩ := capacity j (n+3)
    (fun i => if i<3 then read (input c []) j i else f (i-3))
  have low : ∀ i,i<3 → read (row v) j i=read (input c []) j i := by
    intro i z
    rw [g i (by omega),if_pos z]
  have a := (agreement (mark v) (Mode.seed c []).1 j 3).mp low
  rcases v with _|⟨u,_|⟨r,_|⟨s,w⟩⟩⟩
  · simp at l
  · simp at l
  · simp at l
  have e : u=false := a 0 (by decide)
  have b : r=false := by simpa [row] using a (-1) (by decide)
  have d : s=c := by simpa [row] using a (-2) (by decide)
  subst u r s
  refine ⟨w,by simp at l;omega,fun i z => ?_⟩
  rw [input,g (i+3) (by omega),if_neg (by omega),Nat.add_sub_cancel]

theorem Mode.contact (h : Mode x false) (m : Nat) :
    let j := source m
    run x (j+1) (↑j-1)=false ∧ run x (j+1) j=true ∧ run x (j+1) (↑j+1)=true ∧
    read x j 2=true ∧ read x (j+1) 2=false ∧
    run (branch x j) 2 j≠read x j 4 := by
  let j := source m
  have a := h.evolve (j+1)
  have b := h.evolve (j+2)
  have d := h.evolve (j+1+2)
  have e1 : state false 2=(false,true,true,false,false) := by decide +kernel
  have e2 : state false 3=(true,false,true,true,true) := by decide +kernel
  have e3 : state false 4=(false,true,false,false,false) := by decide +kernel
  rw [stateMod,show (j+1)%8=2 by unfold j source;omega,e1,cells] at a
  rw [stateMod,show (j+2)%8=3 by unfold j source;omega,e2,cells] at b
  rw [stateMod,show (j+1+2)%8=4 by unfold j source;omega,e3,cells] at d
  simp only [Prod.mk.injEq] at a b d
  have u : read x j 2=true := by rw [frame];exact b.1
  have v : read x (j+1) 2=false := by rw [frame];exact d.1
  refine ⟨?_,?_,?_,u,v,(active _ _ _).mpr (by rw [u,v];decide)⟩
  · rw [←a.1,Ruler.frame,show (-2:Int)+↑(j+1:Nat)=↑j-1 by omega]
  · rw [←a.2.1,Ruler.frame,show (-1:Int)+↑(j+1:Nat)=↑j by omega]
  rw [←a.2.2.1,Ruler.frame,show (0:Int)+↑(j+1:Nat)=↑j+1 by omega]

theorem Mode.changed (h : Mode x c) (j u : Nat) :
    Alarm (run (branch x j) u) (↑(j+2+u:Nat)) ↔ c=true ∧ (j+2+u)%8<2 := by
  have g := Stream.single (run x (j+2)) j
  exact h.swapped (t:=j+2)
    (by rw [show (↑(j+2:Nat):Int)-2=↑j by omega];exact ⟨g.1,fun i l => g.2 i (by omega)⟩) u

theorem stopped (j u : Nat) :
    ¬Alarm (run (branch (row []) j) u) (↑(j+2+u:Nat)) := by
  rw [Mode.single.changed]
  simp

theorem missing (j n u : Nat) (l : 2≤n) :
    ¬ Quiet (branch (row []) j) (↑(j+2:Nat)) u n := by
  intro q
  have g := q.alarm l
  rw [←Int.natCast_add] at g
  exact stopped _ _ g

theorem generated (m : Nat) :
    let j := source m
    let x := row []
    read x j 2=true ∧ read x (j+1) 2=false ∧
    run (branch x j) 2 j≠read x j 4 ∧
    (∀ u,¬Alarm (run (branch x j) u) (↑(j+2+u:Nat))) ∧
    ∀ n,2≤n → Reaches x j 2 (branch x j) n ∧
      ∀ u,¬Quiet (branch x j) (↑(j+2:Nat)) u n := by
  obtain ⟨_,_,_,a,b,g⟩ := Mode.single.contact m
  exact ⟨a,b,g,stopped _,fun n l => ⟨all _ _ _ l,fun u => missing _ _ u l⟩⟩

theorem ordinary (w : List Bool) (n d lo : Nat) (l : 2≤n) (o : d%2=1) :
    ∃ m,lo≤m ∧ m<lo+length (n+1) ∧
      read (row []) (d*m) n=false ∧ read (input true w) (d*m) n=true := by
  have g := (Mode.single.opposite (Mode.seed true w)).after 2
  have a : Rightmost (run (input true w) 2) (run (row []) 2) 0 := by
    rw [show (-2:Int)+↑(2:Nat)=0 by decide] at g
    exact g
  obtain ⟨m,b,r,u,v⟩ := reaches (j:=0) (mark []) (markerOnly 2) l a d o lo
  rw [Nat.zero_add] at u
  rw [Nat.zero_add,←run_add,show 2+(d*m+(n-2))=d*m+n by omega] at v
  exact ⟨m,b,r,u,v⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
