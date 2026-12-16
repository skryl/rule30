import Rule30.PentaKeelWidth
import Rule30.PentaMatchSource

/-! Two jobs at the same generated-bit date, on the same service ray.
One raw sample sends exactly one of them to a positive date. -/
namespace Rule30.Penta.Keel.Match
open Penta.Match (input whereAt tape born active halts)
open HiddenTile.Ivy.Fifo (line)
open Rotor.Front.Pair.Compass
open Sail (panel)
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 1200000
local notation "P" => Penta.Match.program

theorem short : Short P := by
  intro k b
  cases b <;> simp [Veil.issue,Penta.Match.program,HiddenTile.Ivy.Fifo.table]

theorem tap : panel.tap 5= -27 := by
  have f : Queue.Fast.Film.Checks (0x36000000000 >>> 12) 42 16
      (32*2^5) ((0x36000000000 >>> 12) ^^^ 1) := by decide +kernel
  exact whereAt 5 12 (Queue.Fast.Film.verify f)

theorem dist : panel.distance 5=25 := by
  have h := tap
  rw [←where_at,Sail.ray] at h
  omega

theorem same (i : Nat) (h : i≤5) :
    load (input true) i=load (input false) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have v : want (input true) i=want (input false) i :=
      (show ∀j : Fin 5,want (input true) j.val=want (input false) j.val by decide +kernel)
        ⟨i,by omega⟩
    rw [load,load,ih (by omega),v]

theorem apart (i : Nat) : key (input true) i=(!key (input false) i) := by
  let t := slot 5 i
  change mark (load (input true) (5+1)+t) 5=(!mark (load (input false) (5+1)+t) 5)
  rw [load,load.eq_2 (input false) 5,same _ (Nat.le_refl _)]
  rw [show want (input true) 5=true by decide,show want (input false) 5=false by decide]
  cases h : mark (load (input false) 5) 5 <;>
    simp only [if_true,if_neg (by decide : false≠true),if_neg (by decide : true≠false),
      Nat.add_right_comm (load (input false) 5) (2^5) t,flip,Bool.not_not]

def raw (b : Bool) := board (input b)
def strobe := atWidth 68 (service 25 5 [key (input false) 3] 3 0)

theorem number (b : Bool) : visit P (input b) 3=67 := by
  have h : line P (input b) 3=[b] := (born b).2.1
  have a : ready 2=62 := by
    have f : beginRay (5+1)=25 := (beginRay.eq_2 5).trans dist
    rw [ready,count,show rank 2=5 by rfl,f]
  rw [visit,h,show (input b).length=2 by rfl,a]
  rfl

theorem issued3 (b : Bool) :
    state P (raw b) 67=service 25 5 [key (input false) 3] 3 0 := by
  have l : line P (input b) 3≠[] := active b 3
  have c := startAt P (input b) 3 (Veil.earlier_live _ _ _ l)
  rw [number b,show line P (input b) 3=[b] from (born b).2.1] at c
  rw [raw,c,issued,station,show (input b).length=2 by rfl,
    show rank 2=5 by rfl,dist,cipher,cipher]
  cases b <;> simp [apart]

theorem shared (b : Bool) : walk P (raw b) 67=strobe := by
  have l : line P (input b) 3≠[] := active b 3
  have m := before P _ _ l
  rw [number] at m
  rw [raw,date P _ short _ (by decide)
    (fun i u => quiet P _ (Nat.le_of_lt u) m)]
  rw [←raw,issued3];rfl

theorem literal (b : Bool) : run (raw b) (32*strobe) (↑(32*strobe)-27)=b := by
  have l : line P (input b) 3≠[] := active b 3
  have g := reads P _ _ l
  rw [number,show line P (input b) 3=[b] from (born b).2.1,←raw,sample,shared] at g
  have h := issued3 b
  rw [state,shared] at h
  rw [bit,site,h] at g
  change run (raw b) (32*strobe) ((-27)+↑(32*strobe))=b at g
  rw [Int.sub_eq_add_neg,Int.add_comm]
  exact g

theorem next (b : Bool) :
    alarm (walk P (raw b) 68)=true ↔ Halts CTS.next CTS.halted (Penta.Match.initial b) := by
  have a := issued3 b
  have z := reads P (input b) 3 (active b 3)
  rw [number,show line P (input b) 3=[b] from (born b).2.1,←raw] at z
  have c : sample P (raw b) 67=b := z
  rw [show 68=67+1 by rfl,(sane ..).1,Keel.next _ _ a rfl,c,halts]
  cases b <;> simp [action,service,done,Veil.issue,Penta.Match.program,HiddenTile.Ivy.Fifo.table]

theorem distinct (f : Nat → Nat) :
    ¬∀ b,f (walk P (raw b) 67)=walk P (raw b) 68 := by
  intro e
  have a := (next false).mpr ((halts _).mpr rfl)
  rw [←e false,shared,←shared true,e true,next,halts] at a
  contradiction

end Rule30.Penta.Keel.Match
