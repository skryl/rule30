import Rule30.HiddenTileReedClock
import Rule30.HiddenTileReedVeto
import Rule30.CompassQueueFlareRetryCommands

/-! Correspondence of both trains with the marked commands.
A fixed receiver stores the first input command, then the generated
one. It uses the same physical site in both intervals. -/
namespace Rule30.HiddenTile.Reed
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry (program target input fuel second middle last secondAge finalAge marks)
open Flare.Retry.Anchor.Duet (Site located)
open Flare.Focus.Path (elapsed)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Mast (writing reading site detector)
open CTS (next initial)

variable (a b : Bool)

theorem loaded : (launchClock a b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk (fuel a b) 1).testBit (36+i.val))=Fast.raw program := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Fast.Clock.table
  congr 1
  funext i
  rw [←(upper a b).run 1 (36+i.val)]
  change frame (start a b) 1 (80+1+↑i.val)=_
  exact congrArg (frame (start a b) 1)
    (show (80:Int)+1+↑i.val=45+↑(36+i.val:Nat) by omega)

theorem firstTap : (launchClock a b).tap 1=77 :=
  (launchClock a b).locate ((upper a b).higher 32) 1 (by
    rw [show (launchClock a b).P=2 from rfl];cases a <;> cases b <;> decide)

theorem secondTap : (launchClock a b).tap 4=45+↑(second a) :=
  (launchClock a b).locate ((upper a b).higher (second a)) 4 (by
    rw [show (launchClock a b).P=2 from rfl];cases a <;> cases b <;> decide +kernel)

def offset (a : Bool) := if a then 18 else 14

theorem childTap : (launchClock a true).tap 7=45+↑(offset a) :=
  (launchClock a true).locate ((upper a true).higher (offset a)) 7 (by
    rw [show (launchClock a true).P=2 from rfl];cases a <;> decide +kernel)

theorem literal :
    start a b ((launchClock a b).tap 1)=a ∧ start a b ((launchClock a b).tap 4)=b := by
  rw [firstTap,secondTap]
  cases a <;> cases b <;> decide

theorem initialSite : Site (launchClock true b) 0 0 0 77 := by
  refine located (q:=launchClock true b) (n:=0) (j:=0) (w:=[b]) (t:=0) (r:=77) rfl rfl ?_
  rw [show 0+1=1 from rfl,firstTap]
  rfl

theorem writerSite :
    Site (launchClock a true) (middle a) 3 (writing a) ↑(site a) := by
  refine located (q:=launchClock a true) (n:=middle a) (j:=3) (w:=[]) (secondAge 0 a true) rfl ?_
  rw [show 3+1=4 from rfl,secondTap]
  cases a <;> rfl

theorem childSite : Site (launchClock a true) (last a true) 6 (reading a) 849 := by
  refine located (q:=launchClock a true) (n:=last a true) (j:=6) (w:=[]) (finalAge 0 a true) rfl ?_
  rw [show 6+1=7 from rfl,childTap]
  cases a <;> rfl

theorem report (i : Nat) : (launchClock a b).RawReport [0,1] 0 i 0 ↔
    (i=0 ∧ a=true) ∨ (i=2 ∧ b=true) :=
  ((launchClock a b).rawMarkedStep (p:=target) (loaded a b)
    ((launchClock a b).start (w:=input a b) rfl) i).symm.trans (marks a b i)

def Window (a : Bool) (i t : Nat) :=
  if i=0 then ∃ k,k≤274 ∧ t=275+14*k else ∃ k,t=4234+delay a true+14*k

theorem commands (t : Nat) :
    detector.fires (run (start a b) t) ↔
      ∃ i,(launchClock a b).RawReport [0,1] 0 i 0 ∧ Window a i t := by
  rw [reports,Train]
  constructor
  · rintro (⟨v,g⟩|⟨v,g⟩)
    · exact ⟨0,(report a b 0).mpr (.inl ⟨rfl,v⟩),g⟩
    rw [v] at g
    exact ⟨2,(report a b 2).mpr (.inr ⟨rfl,v⟩),g⟩
  rintro ⟨i,h,w⟩
  rcases (report a b i).mp h with ⟨rfl,g⟩|⟨rfl,g⟩
  · exact .inl ⟨g,w⟩
  exact .inr ⟨g,by rw [g];exact w⟩

theorem later {i t : Nat} (g : (launchClock a b).RawReport [0,1] 0 i 0)
    (h : Window a i t) :
    (launchClock a b).P*elapsed program (input a b) i<t := by
  rcases (report a b i).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,_,rfl⟩ : ∃ k,k≤274 ∧ t=275+14*k := h
    rw [show (launchClock true b).P*elapsed program (input true b) 0=0 by cases b <;> rfl]
    omega
  obtain ⟨k,rfl⟩ : ∃ k,t=4234+delay a true+14*k := h
  rw [show (launchClock a true).P*elapsed program (input a true) 2=reading a by cases a <;> rfl]
  have l : reading a≤790 := by cases a <;> decide
  omega

theorem unique {i j t : Nat} (f : (launchClock a b).RawReport [0,1] 0 i 0)
    (g : (launchClock a b).RawReport [0,1] 0 j 0)
    (u : Window a i t) (v : Window a j t) : i=j := by
  rcases (report a b i).mp f with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    rcases (report a b j).mp g with ⟨rfl,_⟩|⟨rfl,_⟩
  · rfl
  · simp only [Window,if_true,if_false,show (2:Nat)≠0 by decide] at u v
    obtain ⟨k,l,e⟩ := u
    obtain ⟨m,z⟩ := v
    omega
  · simp only [Window,if_true,if_false,show (2:Nat)≠0 by decide] at u v
    obtain ⟨k,l,e⟩ := v
    obtain ⟨m,z⟩ := u
    omega
  rfl

theorem detects :
    detector.eventually (install.row (input a b)) ↔
      Halts next target.marked (CTS.initial program (input a b)) := by
  rw [placed,eventually]
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with g|g
    · exact ⟨0,(marks a b 0).mpr (.inl ⟨rfl,g⟩)⟩
    exact ⟨2,(marks a b 2).mpr (.inr ⟨rfl,g⟩)⟩
  rintro ⟨i,h⟩
  rcases (marks a b i).mp h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

end Rule30.HiddenTile.Reed
