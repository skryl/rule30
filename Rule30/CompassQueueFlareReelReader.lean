import Rule30.CompassQueueFlareReelRay

/-! For the first two passes, one simultaneous row suffices. Thereafter the external observer retains a count of surviving pairs from the last such read. Site 9 supplies the continuing phase at contacts and site 2 the independent alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t r p : Nat} {b : Bool}

def blank (n : Nat) : Word := List.replicate n false
def stage (v : Word) (r p : Nat) := if p<r then blank v.length else v
def stream (v : Word) (r j : Nat) := source (stage v r (j/2)) j

def contact (n p : Nat) (b : Bool) :=
  if p<2*n then clockAt p b
  else due n + 11*(p-2*n) + if b then 1 else 0
def instant (n j : Nat) := contact n (j/2) (decide (j%2=1))
def taps (f : Nat → Row) (n p : Nat) (b : Bool) :=
  let t := clockAt p b
  List.ofFn fun i : Fin n => (f t (spot n i.val t) ^^ (!b))
def count (f : Nat → Row) (n : Nat) := (taps f n (2*n-1) true).count true

def reader (f : Nat → Row) (n j : Nat) :=
  let p := j/2
  let b := decide (j%2=1)
  if p<2*n then view (taps f n p b) j
  else if f (instant n j) 2 then
    if f (instant n j) 9 then high (live (count f n)).tail
    else low (live (count f n))
  else low []

theorem length (v : Word) (r p : Nat) : (stage v r p).length=v.length := by
  simp only [stage];split <;> simp [blank]

theorem vector (h : p<2*v.length) (r : Nat) (b : Bool) :
    taps (path v r) v.length p b=stage v r p := by
  apply List.ext_getElem
  · rw [taps,List.length_ofFn,length]
  intro i a c
  rw [length] at c
  simp only [taps,List.getElem_ofFn,read c h]
  by_cases d : p<r
  · simp [stage,d,show ¬r≤p by omega,blank]
  simp [stage,d,show r≤p by omega]

theorem tally (h : r<2*v.length) : count (path v r) v.length=v.count true := by
  rw [count,vector (by omega),stage,if_neg (by omega)]

theorem raw_end (h : true ∈ v) (a : r≤2*v.length) (u : 2*v.length≤p) (b : Bool) :
    let t := contact v.length p b
    path v r t 2=true ∧ path v r t 9=b := by
  dsimp only
  rw [west h a _ (by decide),west h a _ (by decide),contact,if_neg (by omega)]
  cases b
  · rw [if_neg (by decide),same (j:=38+2+39*50) (by unfold due date;omega),
      same (i:=38+9+39*↑(due v.length + 11*(p-2*v.length)+0)) (j:=38+9+39*50) (by unfold due date;omega)]
    decide
  rw [if_pos rfl,same (j:=38+2+39*51) (by unfold due date;omega),
    same (i:=38+9+39*↑(due v.length + 11*(p-2*v.length)+1)) (j:=38+9+39*51) (by unfold due date;omega)]
  decide

theorem last (n : Nat) : instant n (4*n)=due n := by
  rw [instant,contact,if_neg (by omega),if_neg (by simp;omega),
    show 4*n/2-2*n=0 by omega]
  omega

theorem physical (a : r<2*v.length) (l : allowed v j) :
    reader (path v r) v.length j=stream v r j := by
  by_cases c : j/2<2*v.length
  · simp only [reader,if_pos c,vector c,stream]
    exact (unpack (.inl (by rw [length];omega))).symm
  have z : stage v r (j/2)=v := if_neg (by omega)
  rw [stream,z]
  by_cases e : true ∈ v
  · have d := raw_end e (by omega : r≤2*v.length) (by omega : 2*v.length≤j/2)
      (decide (j%2=1))
    simp only [reader,if_neg c,instant,d.1,d.2,if_true,tally a,unpack l,
      view,final (by omega : 2*v.length≤j/2),stable (by omega : 2*v.length≤j/2)]
    split <;> split <;> simp_all <;> omega
  have g : j=4*v.length := by
    have := l.resolve_right e;omega
  subst j
  simp only [reader,if_neg c,last,finished e]
  have y := (sounded e r).2.1
  rw [signal] at y
  rw [y,if_neg (by decide)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
