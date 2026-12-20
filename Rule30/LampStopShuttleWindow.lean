import Rule30.LampStopShuttleSites
import Rule30.LampStopShuttlePatch

/-!
Each variable ticket is surrounded by the same two complete command
packets, even at the ends. Through tick 60 the corresponding physical
record has a fixed 2728-cell representation, independent of its
neighbors, position, input length, register and added suffix.
-/
namespace Rule30.LampStop.Shuttle.Record
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2800000

def cut (j : Nat) := 16*(j+1)+7
def focus (m j : Nat) := origin m-326*↑(cut j)
def band (m j : Nat) (i : Int) := focus m j-2994≤i ∧ i<focus m j-266
def cell (b : Bool) : Commands := [1]++instruction b++[0]
def stock (b : Bool) : Row := trit.initial 0 (future (cell b))
def atTime (t : Nat) (b : Bool) (i : Int) := run (stock b) t i

variable {f : Loader} {m j k t : Nat} {a c bs : Word} {u : Commands} {b : Bool} {i : Int}

theorem distinct (h : band m j i) (g : band m k i) : j=k := by
  unfold band focus cut at *
  omega

theorem middle (j : Nat) (m : Nat) :
    anchor m (2*j+3)=focus m j-652 := by
  unfold anchor focus cut
  omega

theorem width (b : Bool) : (cell b).length=10 := by
  rw [cell,List.length_append,List.length_append,size]
  rfl

theorem sectionParts (a c : Word) (b : Bool) :
    ∃ p q : Commands,commands (a++b::c)=p++cell b++q ∧ p.length=cut a.length := by
  have e : ∃ v : Commands,rest c=0::v := by
    cases c with
    | nil => exact ⟨[],rfl⟩
    | cons d c => exact ⟨(rest (d::c)).tail,rfl⟩
  obtain ⟨v,t⟩ := e
  let h : Commands := [0,0,0,0,0,2,0]
  refine ⟨script (stream a)++h,v,?_,?_⟩
  · rw [factor,lead,t,show instruction true=h++[1] from rfl,cell]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [List.length_append,extent,length,show h.length=7 from rfl,cut]
  omega

theorem parts (e : (f bs).2=commands bs++u) (h : bs[j]?=some b) :
    ∃ p q : Commands,(f bs).2=p++cell b++q ∧ p.length=cut j := by
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp h
  let a := bs.take j
  let c := bs.drop (j+1)
  have v : bs=a++bs[j]::c := by
    rw [show bs[j]::c=bs.drop j from (List.drop_eq_getElem_cons l).symm]
    exact (List.take_append_drop j bs).symm
  obtain ⟨p,q,w,g⟩ := sectionParts a c bs[j]
  refine ⟨p,q++u,?_,?_⟩
  · rw [e,←List.append_assoc,←w,←v]
  rw [g,show a.length=j by simp [a,Nat.min_eq_left (Nat.le_of_lt l)]]

private theorem agreement (a : Commands) (v w : Nat → Fin 3) (n : Nat) (l : n<a.length) :
    Machine.stream a v n=Machine.stream a w n := by
  induction a generalizing n with
  | nil => simp at l
  | cons d a ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih _ (by simpa using l)

theorem atPacket (e : (f bs).2=commands bs++u) (h : bs[j]?=some b) (n : Nat) (l : n<10) :
    future (f bs).2 (n+cut j)=future (cell b) n := by
  obtain ⟨p,q,w,g⟩ := parts e h
  rw [w,←g,future,List.append_assoc,Machine.stream_append,Machine.stream_after,
      Machine.stream_append]
  exact agreement _ _ _ n (by rw [width];exact l)

theorem initial (e : (f bs).2=commands bs++u) (h : bs[j]?=some b)
    (lo : focus (f bs).2.length j-3260≤i) (hi : i<focus (f bs).2.length j) :
    (encoding f).row bs i=stock b (i-focus (f bs).2.length j) := by
  have l : cut j+10≤(f bs).2.length := by
    obtain ⟨p,q,w,g⟩ := parts e h
    rw [w,List.length_append,List.length_append,g,width]
    omega
  let m := (f bs).2.length
  let n := (focus m j-i-1).toNat/326
  have r : future (f bs).2 (n+cut j)=future (cell b) n :=
    atPacket e h n (by unfold n m;omega)
  rw [carries _ _ _ (by unfold focus origin at *;omega)]
  simp only [TritLatch.raw,stock,Machine.initial,show trit.width=326 from rfl]
  rw [if_pos (by unfold focus at hi;omega),if_pos (by omega)]
  rw [show (-(i-origin (f bs).2.length)-1).toNat/326=n+cut j by
        unfold n m focus at *;omega,r,
      show (-(i-origin (f bs).2.length)-1).toNat%326=(focus m j-i-1).toNat%326 by
        unfold m focus at *;omega,
      show -(i-focus (f bs).2.length j)-1=focus m j-i-1 by unfold m;omega]

theorem inside (e : (f bs).2=commands bs++u) (h : bs[j]?=some b) (t : Nat)
    (lo : focus (f bs).2.length j-3260+↑t≤i) (hi : i+↑t<focus (f bs).2.length j) :
    run ((encoding f).row bs) t i=atTime t b (i-focus (f bs).2.length j) := by
  unfold atTime
  induction t generalizing i with
  | zero => exact initial e h (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i:=i-1) (by omega) (by omega),
      ih (i:=i) (by omega) (by omega),ih (i:=i+1) (by omega) (by omega)]
    congr 2 <;> omega

theorem fixed (e : (f bs).2=commands bs++u) (h : bs[j]?=some b) (lt : t≤60)
    (l : band (f bs).2.length j i) :
    run ((encoding f).row bs) t i=atTime t b (i-focus (f bs).2.length j) := by
  exact inside e h _ (by unfold band at l;omega) (by unfold band at l;omega)

end Rule30.LampStop.Shuttle.Record
