import Rule30.TrackLyricWestPass

/-! A single predetermined coordinate for empty-tape programs.
After the first productive command the base-eight length of elapsed
strobes is precisely the current tail address in command units.
The sampled cell is on the initial western wavefront iff the command
has removed the last bit, and strictly west of it on a live opening. -/
namespace Rule30.TrackLyric.West.Empty
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 850

def width (q : Nat) := q.log2/3+1
def edgeAge (p : CTS.Program) (n : Nat) := period p*8^n+1
def ray (p : CTS.Program) (t : Nat) : Int :=
  let q := t/period p
  if q≤3 then t+Queue.stop p+1 else (↑t:Int)-2*↑(edgeAge p (width q))
def observe (p : CTS.Program) (x : Row) (t : Nat) := run x t (ray p t)

def expanded (p : CTS.Program) (w : Word) (k : Nat) :=
  w.length<k+(line p w k).length

def liveStart (w : Word) := ∃u : Word,w=true::u ∨ w=false::true::u

def produces (p : CTS.Program) :=
  0<(HiddenTile.Ivy.Fifo.table p 0).length ∧ 0<(HiddenTile.Ivy.Fifo.table p 1).length

variable {p : CTS.Program} {w v : Word} {n k t q : Nat}

theorem prep (h : w≠[]) : liveStart (Weave.input w) := by
  obtain ⟨a,y,rfl⟩ := List.exists_cons_of_ne_nil h
  cases a
  · exact ⟨[false,false,false,false,false,false,false]++Weave.input y,.inl rfl⟩
  exact ⟨[false,false,false,false,false,false]++Weave.input y,.inr rfl⟩

theorem initial (g : produces p) (l : liveStart w) (o : opening p w k t) :
    (t/period p≤3 ∧ line p w k≠[]) ∨ expanded p w k := by
  have h := (measured o).2
  clear o
  cases k with
  | zero =>
    left
    change _+(Queue.body w+1)=8^0*(Queue.body w+1) at h
    rw [Nat.pow_zero,Nat.one_mul] at h
    refine ⟨by omega,?_⟩
    change w≠[]
    obtain ⟨u,rfl|rfl⟩ := l <;> simp
  | succ k =>
    obtain ⟨u,rfl|rfl⟩ := l
    · right
      clear h
      unfold expanded
      induction k with
      | zero =>
        change (true::u).length<1+(HiddenTile.Ivy.Fifo.line p (true::u) 1).length
        rw [HiddenTile.Ivy.Fifo.tick]
        change u.length+1<1+(u++HiddenTile.Ivy.Fifo.table p 0).length
        rw [List.length_append]
        have := g.1
        omega
      | succ k ih => exact Nat.lt_of_lt_of_le ih (lengthNext ..)
    cases k with
    | zero =>
      change _+(Queue.body (false::true::u)+1)=8^1*(Queue.body (true::u)+1) at h
      rw [Queue.body] at h
      exact .inl ⟨by omega,by change true::u≠[];simp⟩
    | succ k =>
      right
      clear h
      unfold expanded
      induction k with
      | zero =>
        change (false::true::u).length<2+(HiddenTile.Ivy.Fifo.line p (false::true::u) 2).length
        rw [HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick]
        change u.length+2<2+(u++HiddenTile.Ivy.Fifo.table p 1).length
        rw [List.length_append]
        have := g.2
        omega
      | succ k ih => exact Nat.lt_of_lt_of_le ih (lengthNext ..)

theorem decodedWidth (a : 8^n≤q) (b : q<8^(n+1)) : width q=n+1 := by
  rw [show 8^n=2^(3*n) by rw [Nat.pow_mul]] at a
  rw [show 8^(n+1)=2^(3*(n+1)) by rw [Nat.pow_mul]] at b
  have := Nat.two_pow_pos (3*n)
  have e : q≠0 := by omega
  have r := (Nat.le_log2 e).mpr a
  have s := (Nat.log2_lt e).mpr b
  unfold width
  omega

theorem address (a : w.length<k+v.length) (l : w≠[])
    (h : q+(Queue.body w+1)=scale k v) :
    3<q ∧ width q=k+v.length := by
  let n := k+v.length-1
  have d : k+v.length=n+1 := by unfold n;omega
  have b := Nat.le_trans (size w) (Nat.pow_le_pow_right (by decide : 0<8)
    (show w.length≤n by omega))
  have c := range k v
  rw [d,Nat.pow_succ] at c
  have m := Nat.pow_le_pow_right (by decide : 0<8)
    (show 1≤n by have := List.length_pos_iff.mpr l;omega)
  have e := (Queue.range (3*k) v).2
  rw [Queue.limit,←Nat.mul_add,Nat.pow_mul,show (2:Nat)^3=8 by decide,launch,d] at e
  exact ⟨by omega,(decodedWidth (n:=n) (by omega) (by omega)).trans d.symm⟩

theorem strict (k : Nat) (h : v≠[]) : scale k v<8^(k+v.length) := by
  obtain ⟨b,y,rfl⟩ := List.exists_cons_of_ne_nil h
  have e := TrackNeedle.strict (3*k) b y
  rw [Queue.limit,←Nat.mul_add,Nat.pow_mul,launch] at e
  exact e

theorem reaches (a : 3<t/period p) (e : Queue.stamp p w+t=edgeAge p (width (t/period p))) :
    observe p ((Queue.code p).row w) t=true := by
  simp only [observe,ray,if_neg (by omega : ¬t/period p≤3)]
  rw [show (↑t:Int)-2*↑(edgeAge p (width (t/period p)))=Queue.start p w-t
    by unfold Queue.start;omega]
  exact (west p w t).1

theorem passed (b : observe p ((Queue.code p).row w) t=true) :
    3<t/period p ∧ edgeAge p (width (t/period p))≤Queue.stamp p w+t := by
  by_cases h : t/period p≤3
  · simp only [observe,ray,if_pos h,clear] at b
    contradiction
  refine ⟨by omega,Nat.le_of_not_gt fun g => ?_⟩
  simp only [observe,ray,if_neg h] at b
  rw [(west p w t).2 _ (by unfold Queue.start;omega)] at b
  contradiction

theorem genuine (o : opening p w k t) (a : expanded p w k) (l : w≠[]) :
    width (t/period p)=k+(line p w k).length ∧
      (observe p ((Queue.code p).row w) t=true ↔ line p w k=[]) := by
  obtain ⟨d,e⟩ := measured o
  obtain ⟨h,r⟩ := address a l e
  refine ⟨r,?_,?_⟩
  · intro b
    have z := (passed b).2
    rw [edgeAge,r,d] at z
    have u := Nat.le_of_mul_le_mul_left (Nat.le_of_succ_le_succ z) (positive p)
    exact Classical.byContradiction fun v => Nat.not_le_of_gt (strict k v) u
  intro b
  apply reaches h
  rw [d,edgeAge,r,b,scale]
  simp [Queue.body]

theorem command (g : produces p) (l : liveStart w) (o : opening p w k t) :
    observe p ((Queue.code p).row w) t=true ↔ line p w k=[] := by
  rcases initial g l o with ⟨r,b⟩|a
  · simp only [observe,ray,if_pos r,clear]
    exact iff_of_false (by decide) b
  have nz : w≠[] := by obtain ⟨u,rfl|rfl⟩ := l <;> simp
  exact (genuine o a nz).2

end Rule30.TrackLyric.West.Empty
