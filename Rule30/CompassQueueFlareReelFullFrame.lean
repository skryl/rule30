import Rule30.CompassQueueFlareReelFullTable

/-! At every positive contact through command four times the input length, every source bit has its own adjacent physical pair. A low first cell means that the two cells are the actual generated pair. A high first cell means the slot is absent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def frame (y : Row) (p : Bool) (x : Int) : Frame :=
  (if p then false else y (x-2),y (x-1),y x)
def pairPin (n i t : Nat) := port n i+↑t-(if label i then 1 else 2)
def rawPair (y : Row) (n i t : Nat) := (y (pairPin n i t),y (pairPin n i t+1))

variable {v : Word} {n i j t : Nat} {x : Int}

theorem clear_west (h : i<v.length) (a : x<port v.length i)
    (u : port v.length i-2≤x) : layout v x=bare x := by
  have g := side h
  rw [layout,if_neg (by omega),reservoir,if_neg]
  rw [selection]
  rintro ⟨j,_,rfl⟩
  have p := amount (label i)
  have q := amount (label j.val)
  unfold port at a u
  rcases Nat.lt_trichotomy (lane v.length i) (lane v.length j.val) with l|l|l
  · have := spacing l v.length;omega
  · have e := (same_lane h j.isLt).mp l;subst i;omega
  have := spacing l v.length;omega

theorem eastern (h : i<v.length) (u : t+1≤range v.length) (d : Int) (l : 1≤d) (k : d≤2) :
    run (layout v) t (port v.length i+↑t+d)=bit (bias (label i)+d+40*↑t) := by
  rw [cone h (by omega) (by omega),Mill.Socket.orbit]
  exact same (by unfold port slot bias;omega)

theorem frame_step (h : i<v.length) (u : t+1≤range v.length) :
    frame (run (layout v) (t+1)) (label i) (port v.length i+↑(t+1:Nat))=
    evolve (label i) t (frame (run (layout v) t) (label i) (port v.length i+↑t)) := by
  let a := port v.length i+↑t
  have e : port v.length i+↑(t+1:Nat)=a+1 := by unfold a;omega
  rw [e,evolve]
  rw [←eastern h u 1 (by decide) (by decide),←eastern h u 2 (by decide) (by decide)]
  simp only [run,frame,Rule30.step,show a+1-2=a-1 by omega,show a-1-1=a-2 by omega,
    show a-1+1=a by omega,show a+1-1=a by omega,show a+1+1=a+2 by omega]
  cases label i <;> rfl

theorem tracks (h : i<v.length) (l : t≤range v.length) :
    frame (run (layout v) t) (label i) (port v.length i+↑t)=table (label i) v[i] t := by
  induction t with
  | zero =>
    rw [table_start,run,frame,Int.natCast_zero,Int.add_zero,literal h,
      clear_west h (by omega) (by omega),clear_west h (by omega) (by omega),bare,bare]
    rw [same (j:=bias (label i)-2) (by unfold port slot bias;omega),
      same (i:=38+(port v.length i-1)) (j:=bias (label i)-1) (by unfold port slot bias;omega)]
  | succ t ih =>
    rw [frame_step h l,ih (by omega),table_step]

theorem raw_pair (y : Row) (n i t : Nat) :
    rawPair y n i t=pairOf (label i) (frame y (label i) (port n i+↑t)) := by
  rw [rawPair,pairOf,pairPin,frame]
  cases label i
  · simp only [Bool.false_eq_true,if_false]
    rw [show port n i+↑t-2+1=port n i+↑t-1 by omega]
  simp

theorem record_at (h : i<v.length) (a : 0<j) (l : j≤4*v.length) :
    let t := tick v.length j
    let q := rawPair (run (layout v) t) v.length i t
    run (layout v) t (port v.length i+↑t)=v[i] ∧ q.1=(!v[i]) ∧
    selectedWord q=(if v[i] then [false,label i] else []) := by
  have g := tracks h (fast_bound l)
  have q : fast j%143=(if j%2=1 then 126 else 132) := by
    unfold fast;rw [if_neg (by omega)];split <;> omega
  have e := table_read (label i) v[i] (decide (j%2=1))
  have b : table (label i) v[i] (fast j)=
      table (label i) v[i] (if decide (j%2=1) then 126 else 132) := by
    simp only [table,q,decide_eq_true_eq];split <;> rfl
  dsimp only at e ⊢
  rw [tick,if_pos l,raw_pair]
  rw [←b,←g] at e
  exact e

theorem raw (h : i<v.length) (l : j≤4*v.length) :
    let t := tick v.length j
    run (layout v) t (port v.length i+↑t)=v[i] := by
  by_cases a : j=0
  · subst j
    dsimp only
    rw [tick,if_pos (by omega),show fast 0=0 by decide,run,Int.natCast_zero,Int.add_zero,literal h]
  exact (record_at h (by omega) l).1

theorem sampled (l : j≤4*v.length) : taps (run (layout v)) v.length j=v := by
  apply List.ext_getElem
  · rw [taps,List.length_ofFn]
  intro i _ c
  simp only [taps,List.getElem_ofFn,raw c l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
