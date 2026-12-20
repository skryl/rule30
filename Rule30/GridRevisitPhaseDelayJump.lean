import Rule30.GridRevisitPhaseDelayQueryInput

/-!
Replace the fixed alternating program by any unary program on
the same western tape. The arrival delay chooses how many of these
commands have executed when the first stationary marker is written.
Every later instruction acts on the same live register.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Jump
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
open Unary (Program Ahead eval skip)
open Scan (Launched Mark)
open Seek (Bits Initial selected)

def install (x : Row) (v : Program) : Row := fun i =>
  if i< -1194 then Unary.cell (v (index i)) (31+32*index i) (offset i)
  else if i<0 then station i else x i

theorem east (x : Row) (v : Program) (i : Int) (l : 0≤i) : install x v i=x i := by
  rw [install,if_neg (by omega),if_neg (by omega)]

theorem west (x y : Row) (v : Program) (i : Int) (l : i<0) :
    install x v i=install y v i := by
  rw [install,install,if_pos l,if_pos l]

theorem fixed (x : Row) (v : Program) (i : Int) (l : i< -1194)
    (e : v (index i+17)=v (index i)) : install x v (i-84711)=install x v i := by
  have a : index (i-84711)=index i+17 := by unfold index;omega
  have b : offset (i-84711)=offset i := by unfold offset;omega
  rw [install,install,if_pos (by omega),if_pos l,a,b,e,Unary.cell,Unary.cell,Unary.body,
    Unary.body,body,body,show (31+32*(index i+17))%34=(31+32*index i)%34 by omega,
    show (31+32*(index i+17)+19)%34=(31+32*index i+19)%34 by omega]

theorem finite (x : Row) (u : List Unary.Op) (i : Int) (l : i< -1194-4983*↑u.length) :
    install x (Unary.finite u) i=Unary.cell .hold (31+32*index i) (offset i) := by
  have e : u.length≤index i := by unfold index;omega
  rw [install,if_pos (by omega),Unary.finite,List.getElem?_eq_none e]
  rfl

theorem ahead (x : Row) (v : Program) : Ahead (install x v) 0 18 v := by
  constructor
  · intro i l
    rw [install,if_neg (by omega),if_pos (by omega),←Delay.west [] _ (by omega)]
    exact (Delay.ahead []).1 i l
  intro n
  constructor
  · intro i l
    let k : Int := 0-1194-4983*↑n-3789+↑i
    have e : index k=n := by unfold index k;omega
    have r : offset k=3788-i := by unfold offset k;omega
    rw [install,if_pos (by omega),e,r,Unary.cell,if_pos (by omega),
      show 3788-(3788-i)=i by omega]
  intro i l
  let k : Int := 0-1194-4983*↑n-3789-1194+↑i
  have e : index k=n := by unfold index k;omega
  have r : offset k=4982-i := by unfold offset k;omega
  rw [install,if_pos (by omega),e,r,Unary.cell,if_neg (by omega),
    show 4982-(4982-i)=i by omega]

variable {x : Row} {v : Program} {k p t : Nat} {a b f z : Bits}

theorem border (v : Program) (e : Border (frame x t) 0 p) :
    Border (frame (install x v) t) 0 p := by
  obtain ⟨q,r,l⟩ := e
  refine ⟨q,fun i g => ?_,l⟩
  rw [Ruler.same (east x v) t _ (by omega)]
  exact r i g

theorem launch (h : In x 0 k) (v : Program) : Launched (install x v) 0 k v := by
  refine ⟨ahead _ _,fun i e => border v (h.2.1 i e),fun i l => ?_,h.2.2.2⟩
  rw [Ruler.same (east x v) _ _ (by omega)]
  exact h.2.2.1 i l

theorem sleeping (h : Sleep x 0) (v : Program) : Dormant (install x v) 0 v :=
  ⟨ahead _ _,fun t => border v (h.2 t)⟩

theorem resume (v : Program) (d : Bool) (k n : Nat) :
    eval (skip v k) (eval v d k) n=eval v d (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval,ih,skip,←Nat.add_assoc,eval]

theorem live (h : Launched x 0 k v) (n : Nat) :
    run x (time k+3742*n) (-175-1241*↑n)=eval v true (2*k+n) := by
  have r := (h.enter.travel Unary.certified n).1.raw
  rw [frame,←run_add,resume,show (0:Int)-694-4983*↑n+519+↑(3742*n:Nat)= -175-1241*↑n by omega] at r
  exact r

theorem assign (h : Launched x 0 k v) (d : Bool) (n : Nat) :
    run (put (run x (time k)) (-175) d) (3742*n) (-175-1241*↑n)=eval (skip v (2*k)) d n := by
  have r := ((h.enter.write d).travel Unary.certified n).1.raw
  rw [frame,show (0:Int)-694+519= -175 by decide,
    show (0:Int)-694-4983*↑n+519+↑(3742*n:Nat)= -175-1241*↑n by omega] at r
  exact r

def machine (a b f z : Bits) (v : Program) := install (Query.board a b f z) v
def address (a b : Bits) (k : Nat) := 10+Query.beats a b k

theorem active (g : Initial f z k) (a b : Bits) (v : Program) :
    Launched (machine a b f z v) 0 (address a b k) v :=
  launch ((Query.installed a b f z).active g) v

theorem inactive (g : ∀k, ¬selected f z k) (a b : Bits) (v : Program) :
    Dormant (machine a b f z v) 0 v :=
  sleeping ((Query.installed a b f z).inactive g) v

theorem decision (a b f z : Bits) (v : Program) :
    Query.Signal (machine a b f z v) ↔ ∃k,selected f z k := by
  constructor
  · rintro ⟨t,d,m⟩
    exact Classical.byContradiction fun u =>
      (inactive (fun i g => u ⟨i,g⟩) a b v).never t d m
  rintro ⟨k,g⟩
  obtain ⟨i,e⟩ := Seek.begins g
  exact ⟨_,_,((active e a b v).marked.2 _).mpr rfl⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Jump
