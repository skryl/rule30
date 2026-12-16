import Rule30.CouplerCopySource

/-! Each dropped mark was really created by a live append. The earlier
one loses every bit before the queue reaches the next copy. The control
makes no 0110 at any command boundary. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Copper
open Flag (mark carries front scan scanned)
open CTS (halted)
set_option maxRecDepth 4096

open Flag.State

variable (n : Nat) (b : Bool)

theorem pending (m : Nat) :
    (current n false (visit m+2)).tape=[true,false] ∧
    (current n false (visit m+3)).tape=false::mark ∧
    (current n false (visit m+4)).tape=mark := by
  rw [move,move,move,renewed,(regenerate _ (phase m)).1]
  exact ⟨(regenerate _ (phase m)).2.1,(regenerate _ (phase m)).2.2,rfl⟩

theorem productive (i : Nat) : ¬halted (current n b i) := by
  intro h
  have z (d : Nat) (u : i≤d) : (current n b d).tape=[] := by
    rw [show d=i+(d-i) by omega,move]
    change (Siren.after _ _).tape=_
    rw [Siren.freeze h]
    exact h
  cases b
  · have t := z (visit i) (by unfold visit;omega)
    rw [renewed] at t
    contradiction
  have t := z (command n+4+24*i) (by omega)
  rw [recurring] at t
  contradiction

theorem alive (i : Nat) : live program (input n b) i :=
  fun j _ => productive n b j

theorem first :
    carries (current n false 15).tape ∧
      ∀i<15,¬carries (current n false i).tape := by
  refine ⟨by rw [ready];exact ⟨[],[],rfl⟩,?_⟩
  intro i h
  by_cases g : i≤12
  · refine Flag.noCopy (CTS.initial program (input n false)) 12 (Nat.le_refl _)
      relay ?_ (by change scan init (stem++relay)≠bad;decide) i g
    change (current n false 12).tape=stem.drop 12++relay
    rw [stored];rfl
  rcases show i=13 ∨ i=14 by omega with rfl|rfl
  · rw [show 13=12+1 by decide,move,stored]
    exact Flag.clean (w:=[false,true]) (by decide)
  rw [show 14=12+2 by decide,move,stored]
  exact Flag.clean (w:=[true]) (by decide)

theorem sizeExtra : (extra n).length=gap n+2 := by
  simp [extra,zeros]

theorem sizeLong : (input n true).length=command n+1 := by
  rw [input,if_pos rfl,List.length_append,sizeExtra,show stem.length=12 from rfl]
  unfold gap command;omega

private theorem rest (j : Nat) (w : Word) : (zeros j++w).drop j=w := by
  simp [zeros]

theorem suffix : (input n true).drop (command n)=[true] := by
  have h : command n=stem.length+1+gap n := by
    rw [show stem.length=12 by decide];unfold gap command;omega
  rw [input,if_pos rfl,h,←List.drop_drop,←List.drop_drop,List.drop_left,extra,
    List.drop_succ_cons,List.drop_zero,rest]

private theorem scanZeros (m : Nat) : scan one (zeros m)=one := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [zeros,List.replicate_succ,scan];exact ih

theorem quietStart (i : Nat) (h : i≤command n) : ¬carries (current n true i).tape := by
  refine Flag.noCopy (CTS.initial program (input n true)) (command n)
    (by change command n≤(input n true).length;rw [sizeLong];omega)
    relay ?_ ?_ i h
  · change (current n true (command n)).tape=(input n true).drop (command n)++relay
    rw [bypass,suffix];rfl
  change scan init (input n true++relay)≠bad
  rw [input,if_pos rfl,scanned,scanned,extra,show scan init stem=one by rfl,
    scan,scanned,show gap n=(5+12*n)+1 by unfold gap;omega]
  rw [zeros,List.replicate_succ,scan]
  change scan (scan (scan one (zeros (5+12*n))) [true]) relay≠bad
  rw [scanZeros];decide

private theorem safeSegment (k : Nat) (g : k=3 ∨ k=7 ∨ k=11) (i : Nat) (h : i≤8) :
    ¬carries (iterateSource CTS.next (cfg k stay) i).tape := by
  refine Flag.noCopy (cfg k stay) 8 (Nat.le_refl _) stay ?_ ?_ i h
  · rcases g with rfl|rfl|rfl <;> rfl
  exact (by decide : scan init (stay++stay)≠bad)

theorem quiet (i : Nat) : ¬carries (current n true i).tape := by
  by_cases f : i≤command n
  · exact quietStart n i f
  by_cases e : i≤command n+4
  · rw [show i=command n+(i-command n) by omega,move,bypass]
    exact Flag.noCopy (cfg 7 other) 4 (Nat.le_refl _) stay rfl
      (by decide : scan init (other++stay)≠bad) _ (by omega)
  let j := (i-(command n+4))/24
  let r := i-(command n+4+24*j)
  have p : i=command n+4+24*j+r := by unfold r j;omega
  have q : r<24 := by unfold r j;omega
  rw [p,move,recurring]
  by_cases v : r≤8
  · exact safeSegment 11 (by omega) r v
  rw [show r=8+(r-8) by omega,plus,
    show iterateSource CTS.next (cfg 11 stay) 8=cfg 7 stay from rfl]
  by_cases m : r-8≤8
  · exact safeSegment 7 (by omega) _ m
  rw [show r-8=8+(r-16) by omega,plus,show iterateSource CTS.next (cfg 7 stay) 8=cfg 3 stay from rfl]
  exact safeSegment 3 (by omega) _ (by omega)

theorem marker : (∃ i, carries (current n b i).tape) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(first n).1⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => quiet n i h) (by decide)

end Rule30.Coupler.Copy
