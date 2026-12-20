import Rule30.GridRevisitPhaseForkWakeSubtractLoop

/-!
A delayed command reaches the operating register. A request at 4k
allows 135k+1 unconditional cycles and then one computation with the
freshly loaded command bit. The register can be rewritten on any of
those cycles. The incoming command is unchanged by that intervention.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Loop
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Table.Logic (number)
set_option maxHeartbeats 2000000

def due (k : Nat) := 55318+36720*k
def Incoming (x : Row) (k : Nat) (c : Bool) (u : Nat) :=
  u≤due k ∧ Drive x u (due k-u) ∧
  Strip (frame x (due k-u)) port (Table.size false c c) (Table.detail false c c)

def source (q : Bits) (c : Bool) :=
  Fetch.place (Xor.machine q (fun _ => false) (Table.Logic.ops false))
    (-27555) 449 (Table.Logic.jobs c)
def load (q : Bits) (c : Bool) (v : Nat) :=
  patch (board (source q c) (-54395) 475 52447) v
def program (k : Nat) (c : Bool) (v : Nat) := load (Table.Logic.ask k) c v

variable {x y : Row} {k u n m t v : Nat} {c : Bool}

theorem Incoming.tail (a : Incoming x k c u) (l : u+t≤due k) :
    Incoming (frame x t) k c (u+t) := by
  have r := a.2.1.tail (n:=t) (by omega)
  rw [show due k-u-t=due k-(u+t) by omega] at r
  refine ⟨l,r,?_⟩
  rw [←Ruler.add,show t+(due k-(u+t))=due k-u by omega]
  exact a.2.2

theorem Incoming.congr (a : Incoming x k c u) (e : ∀i,port≤i → y i=x i) : Incoming y k c u := by
  refine ⟨a.1,a.2.1.congr e,?_⟩
  intro i l
  rw [Ruler.same e _ _ (by omega)]
  exact a.2.2 i l

theorem Incoming.edit (a : Incoming x k c u) (n w : Nat) :
    Incoming (set x n w) k c u :=
  a.congr (by
    intro i l
    apply set_else <;> unfold port at l <;> unfold ray <;> omega)

theorem incoming (k : Nat) (c : Bool) (v : Nat) : Incoming (program k c v) k c 0 := by
  let x := machine k false false c
  have s : source (Table.Logic.ask k) c=Table.Logic.chain k false false c := by
    have q : Table.Logic.word k false=(fun _ => false) := by funext i;simp [Table.Logic.word]
    rw [Table.Logic.chain,Table.Logic.initial,q]
    rfl
  rw [program,load,s]
  suffices a : Incoming x k c 0 from a.congr (far x v)
  let j : Int := -54395
  let t := 52447+2438+34*number k false false
  have eq : due k=t+229 := by
    rw [due,show t=54885+34*(1080*k+2*3) from rfl];omega
  obtain ⟨q,w,_⟩ := placed (Table.Logic.chain k false false c) j 475 52447
  obtain ⟨l,h,f⟩ := Table.prepare q w (Table.transport (Table.Logic.pulse k false false c) east)
  have e : Half.parity (number k false false)=false := by
    rw [Half.parity,decide_eq_false (by unfold number;omega)]
  rw [e] at l
  have o : frame x t (j-3261+33)=c :=
    (h 33 (entrance c).1).trans (entrance c).2.1
  have r : put (frame x t) (j-3261+33) c=frame x t := by
    funext i
    rw [put]
    split
    · subst i;exact o.symm
    rfl
  have a := Table.fly l h c
  change LampStop.Octave.Half.Band.Flight (fun i => Table.clock (0+i))
    (put (frame x t) (j-3261+33) c) port 229 _ _ at a
  rw [r] at a
  rw [Incoming,eq,Nat.sub_zero,Ruler.add]
  refine ⟨Nat.zero_le _,?_,a.2⟩
  intro i b
  by_cases z : i<t
  · have g := f i z
    unfold LampStop.Octave.Half.Band.Pair at g ⊢
    dsimp only at g ⊢
    rw [Table.clock,show (603+0+i)%68=(Table.back (52447+2438)+i)%68 by
      unfold Table.back;omega]
    exact g
  have g := a.1 (i-t) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at g
  unfold LampStop.Octave.Half.Band.Pair at g ⊢
  dsimp only at g ⊢
  rw [Table.clock,show (603+0+i)%68=(0+(i-t))%68 by unfold t number at *;omega]
  exact g

theorem Incoming.final (a : Incoming x k c u) (s : Memory x u v) :
    let t := due k-u
    frame x t (ray+2)=units (k+v) ∧
    Gate (frame x (t+44)) ray (units ((k+v)/2)) (units (k+v)) c := by
  have g := s.progress a.2.1 (Nat.le_refl _)
  rw [Memory,Nat.add_sub_of_le a.1] at g
  have e : state (seed v+due k)=inlet (k+v) false false := by
    rw [inlet,state,state,show (seed v+due k)%1088=
      (229+68*Table.Logic.index false false+36720*(k+v))%1088 by
      rw [show Table.Logic.index false false=3 by rfl];unfold due seed;omega]
  rw [e] at g
  obtain ⟨q,r⟩ := active a.2.2 g
  have h := Subtract.gate r
  rw [←Ruler.add,twos,trigger] at h
  simp only [Bool.false_and,Bool.xor_false,Bool.not_false,Bool.and_true] at h
  exact ⟨q,h⟩

theorem cycle (k : Nat) (c : Bool) (v n : Nat) (l : n≤135*k) :
    Memory (frame (program k c v) (tickAt n)) (tickAt n) v := by
  have h : Memory (program k c v) 0 v := loaded _ _
  have g := h.progress (incoming k c v).2.1 (n:=tickAt n) (by unfold tickAt due;omega)
  rwa [Nat.zero_add] at g

theorem final (k : Nat) (c : Bool) (v : Nat) :
    let x := program k c v
    let t := due k+44
    Gate (frame x t) ray (units ((k+v)/2)) (units (k+v)) c ∧
    value (frame x t ray) (frame x t (ray+2))=part v (135*k+1) ∧
    value (frame x (t+2) ray) (frame x (t+1) (ray+2))=(part v (135*k+1)+4-c.toNat)%4 := by
  have a := ((incoming k c v).final (loaded _ v)).2
  simp only [Nat.sub_zero] at a
  have r : value (units ((k+v)/2)) (units (k+v))=part v (135*k+1) := by
    rw [value,units,units]
    by_cases s : (k+v)%2=1 <;> by_cases l : (k+v)/2%2=1 <;>
      simp [s,l,part] <;> omega
  dsimp only
  refine ⟨a,?_,?_⟩
  · rw [a.1,a.2.1,r]
  rw [Ruler.add _ (due k+44) 2,Ruler.add _ (due k+44) 1,a.update,r]

theorem write (k : Nat) (c : Bool) (v w n : Nat) (l : n≤135*k) :
    let y := set (frame (program k c v) (tickAt n)) n w
    (∀m,n≤m → m≤135*k → Memory (frame y (tickAt m-tickAt n)) (tickAt m) w) ∧
    Gate (frame y (due k-tickAt n+44)) ray (units ((k+w)/2)) (units (k+w)) c := by
  have g := (cycle k c v n l).edit w
  have a := ((incoming k c v).tail (t:=tickAt n) (by unfold tickAt due;omega)).edit n w
  rw [Nat.zero_add] at a
  refine ⟨?_,(a.final g).2⟩
  intro m s r
  have z := g.progress a.2.1 (n:=tickAt m-tickAt n) (by unfold tickAt due;omega)
  rwa [Nat.add_sub_of_le (by unfold tickAt;omega : tickAt n≤tickAt m)] at z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Loop
