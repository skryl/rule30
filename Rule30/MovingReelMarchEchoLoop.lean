import Rule30.MovingReelMarchEchoRay

/-!
The whole western rail is constructed by prefix agreement. Its
shifted return is exact, so the same reader operates indefinitely.
All runs share one eventually periodic west and blank east.
-/
namespace Rule30.MovingReel.March.Echo
open ForwardLoom.Braid (view view_run)
open Diagonal.Packets.Spatial (determines)

def install (p : Row) := route commands (probe p)
def layer : Nat → Row
  | 0 => fun _=>false
  | k+1 => install (layer k)

def rail : Row := fun j=>layer (-j).toNat j
def start (b : Bool) : Row := fun j=>if j<0 then rail j else Fifo.seed false b j
def frame (z : Row) (n : Nat) := view (run z (1573*n)) (-673*(n:Int))

structure Ready (z : Row) (again b : Bool) : Prop where
  west : West z rail
  incomingData : Has z (incoming again b)

variable {x y z : Row} {k t : Nat} {again b : Bool}

theorem count : commands.length=57 := by decide +kernel

theorem installClose (h : Agree x y k) : Agree (install x) (install y) (k+1) := by
  have e := through (probeClose h) commands
  rw [count] at e
  exact fun j l g=>e j (by omega) g

theorem stable (h : k≤t) : Agree (layer k) (layer t) k := by
  induction k generalizing t with
  | zero => intro j l g;omega
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t => rw [layer,layer];exact installClose (ih (by omega))

theorem approximation (k : Nat) : Agree rail (layer k) k :=
  fun j l g=>stable (show (-j).toNat≤k by omega) j (by omega) g

theorem fixed : West rail (install rail) := by
  intro j l
  let k := (-j).toNat
  have f := approximation (k+1) j (by unfold k;omega) l
  rw [layer] at f
  exact f.trans (installClose (approximation k) j (by unfold k;omega) l).symm

theorem begin (b : Bool) : Ready (start b) false b := by
  refine ⟨fun j l=>by rw [start,if_pos l],?_⟩
  rw [Has,Center.words_equal (y:=Fifo.seed false b) (b:=0)
    (fun _ _=>by rw [start,if_neg (by omega)])]
  cases b <;> decide +kernel

theorem independent (b : Bool) (j : Int) (h : j≠11) : start b j=start false j := by
  simp only [start,Fifo.seed,if_neg h]

theorem input (b : Bool) : start b 11=b := by simp [start,Fifo.seed]

theorem blank (b : Bool) (j : Int) (h : 24≤j) : start b j=false := by
  simp [start,Fifo.seed,show ¬j<0 by omega,show ¬j<24 by omega,
    show j≠11 by omega,show j≠12 by omega]

theorem Ready.written (h : Ready z again b) :
    West (station z 57) (probe rail) ∧ Has (station z 57) (archive b) := by
  have w : West z (route commands (probe rail)) :=
    fun j l=>(h.west j l).trans (fixed j l)
  have e := stored again b w h.incomingData
  rw [count] at e;exact e

theorem Ready.next (h : Ready z again b) :
    Ready (view (run z 1573) (-673)) true b := by
  have e := receive h.written.1 h.written.2
  rw [show view (run (station z 57) 91) 68=view (run z 1573) (-673) by
    funext j
    rw [station,view_run,view,view,view,←run_add,
      show 26*57+91=1573 by decide,
      show position 57+(68+j)= -673+j by unfold position;omega]] at e
  exact ⟨e.1,e.2⟩

theorem recur (b : Bool) (n : Nat) : Ready (frame (start b) n) (decide (0<n)) b := by
  induction n with
  | zero =>
    rw [show frame (start b) 0=start b by funext j;simp [frame,view,run]]
    exact begin b
  | succ n ih =>
    rw [show frame (start b) (n+1)=view (run (frame (start b) n) 1573) (-673) by
      funext j
      rw [frame,frame,view_run,view,view,view,Nat.mul_succ,run_add]
      congr 1;omega,decide_eq_true (by omega : 0<n+1)]
    exact ih.next

set_option exponentiation.threshold 3200 in
theorem periodic :
    ∃s r : Nat,0<r ∧ s+r≤2^3146 ∧
      ∀b j,j≤(-2247:Int)-s → start b (j-r)=start b j := by
  have e := (begin false).next.west
  have h := determines (r:=start false) (a:= -2247) (d:=2246)
    (s:=0) (t:=1573) (by decide) (by decide) (by
      intro i l
      have g := e (i+2246) (by omega)
      rw [view,show (-673:Int)+(i+2246)=i+↑(1573:Nat) by omega] at g
      rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,run,
        Int.natCast_zero,Int.add_zero,g]
      exact ((begin false).west _ (by omega)).symm)
  obtain ⟨s,r,f,g,m⟩ := h.repeats
  refine ⟨s,r,f,g,fun b j l=>?_⟩
  rw [independent b _ (by omega),independent b j (by omega),m j l]

end Rule30.MovingReel.March.Echo
