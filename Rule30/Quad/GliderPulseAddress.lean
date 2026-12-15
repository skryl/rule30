import Rule30.Quad.GliderPulseSilent

/-! A single absolute column performs the lookup on the same seeds
as Fetch. Only the selected record needs the fixed second pair. -/
namespace Rule30.Quad.Glider.Pulse
open Branch (Block)
open Tally (program)
open Threshold (pause)
open Fetch (Memory code input bits slot width arrival Record)
open Lamp.Block (total)

theorem ending (w : Block) (m : Memory) :
    program (code w m) ((code w m).length-1)=pause := by
  obtain ⟨v,h,_,_⟩ := Fetch.bank_split m (w.length+1) 0 (by omega)
  have e : ∃ b : Block,code w m=b++[pause] := by
    refine ⟨Fetch.start w ++ v ++ List.replicate 23 pause ++ Fetch.task (m 0) ++
      List.replicate 17 pause,?_⟩
    rw [code,h,Fetch.bank,List.append_nil,Fetch.page,
      show List.replicate 18 pause=List.replicate 17 pause++[pause] by rfl]
    simp only [List.append_assoc]
  obtain ⟨b,g⟩ := e
  rw [g,List.length_append,show [pause].length=1 by rfl,Nat.add_sub_cancel,
    Lamp.Block.suffixOp _ _ _ (Nat.le_refl _),Nat.sub_self]
  rfl

theorem positive (w : Block) (m : Memory) (p : 0<total w) : ¬seen (input w m) := by
  have z := Fetch.totals w m
  apply delayed (w:=code w m) (by unfold width at z;omega) _ (ending w m)
  change 84≤total (code w m)
  omega

theorem selected (w : Block) (m : Memory) (d : Nat) (z : total w= -(d:Int))
    (c : (m d).c=true) (e : (m d).d=true) :
    first (input w m) (arrival w.length d+offset (m d).control) (m d).control := by
  have b := Threshold.lowerBound w
  have r := (Fetch.located w m d (by omega)).1
  obtain ⟨u,v⟩ := Fetch.schedule w m d d z (Nat.le_refl _)
  simp only [Fetch.delay,Fetch.offset,Nat.sub_self,Nat.mul_zero,Nat.add_zero,
    Int.natCast_zero,Int.mul_zero] at u v
  rw [←u]
  apply aligned r c e
  rw [(Fetch.totals w m).1,u]
  exact v

theorem receives (w : Block) (m : Memory) (d : Nat) (z : total w= -(d:Int))
    (c : (m d).c=true) (e : (m d).d=true) :
    let x := input w m
    let t := arrival w.length d
    let u := t+offset (m d).control
    Fetch.Display x t 0 (m d) ∧ first x u (m d).control ∧
      t+4946<u ∧ run x (t+4946) (-1561)=run x (u+12) (-1757) := by
  have a := (Fetch.selected w m d z).2
  have h := selected w m d z c e
  refine ⟨a,h,?_,?_⟩
  · dsimp only
    have f : 4946<offset (m d).control := by unfold offset;split <;> decide
    omega
  dsimp only
  have y := a.answer
  rw [show (0:Int)-1561= -1561 by omega,Record.value,c,e] at y
  rw [y,h.1.2]
  cases (m d).control <;> decide

theorem verdict {x : Row} {t : Nat} {q : Bool} (h : first x t q) : reports x ↔ q=true := by
  constructor
  · rintro ⟨s,g⟩
    rcases Nat.lt_trichotomy s t with a|a|a
    · exact False.elim (h.2 s (Nat.zero_le _) a g.1.1)
    · subst s;exact h.1.2.symm.trans g.1.2
    exact False.elim (g.2 t (Nat.zero_le _) a h.1.1)
  rintro rfl
  exact ⟨t,h⟩

theorem readout (w : Block) (m : Memory) (c : ∀ i≤w.length,(m i).c=true ∧ (m i).d=true) :
    reports (input w m) ↔ total w≤0 ∧ (m (-total w).toNat).control=true := by
  by_cases g : total w≤0
  · have l := Threshold.lowerBound w
    have a := c (-total w).toNat (by omega)
    rw [verdict (selected w m (-total w).toNat (by omega) a.1 a.2),and_iff_right g]
  constructor
  · rintro ⟨t,h⟩
    exact False.elim (positive w m (by omega) ⟨t,h.1.1⟩)
  exact fun e => False.elim (g e.1)

theorem lookup (w : Block) (v : Nat → Bool) :
    reports (input w (bits v)) ↔ total w≤0 ∧ v (-total w).toNat=true := by
  rw [readout _ _ (by intro i _;exact ⟨rfl,rfl⟩)]
  simp [bits,Record.control,Tally.answer]

theorem same (w : Block) (v : Nat → Bool) :
    reports (input w (bits v)) ↔ Fetch.Sensor.accepts (input w (bits v)) := by
  rw [lookup,Fetch.Sensor.receives]
  simp [bits,Record.value,Record.control,Tally.answer]

theorem states (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ i≤n,∀ v : Nat → Bool,
      done ((Fetch.patch n i v).foldl read start)=true ↔ reports (input (Fetch.query n i) (bits v))) :
    2^(n+1)≤k := by
  apply Fetch.states n k start read done
  intro i e v
  exact (ok i e v).trans (same _ _)

theorem statesReverse (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ i≤n,∀ v : Nat → Bool,
      done ((Fetch.patch n i v).reverse.foldl read start)=true ↔
      reports (input (Fetch.query n i) (bits v))) : n+1≤k := by
  apply Fetch.statesReverse n k start read done
  intro i e v
  exact (ok i e v).trans (same _ _)

end Rule30.Quad.Glider.Pulse
