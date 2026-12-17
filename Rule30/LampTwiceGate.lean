import Rule30.LampTwiceChoice

/-!
At a high gate, sites three, four and six control whether the next
gate reads site five. The test compares the new fifth cell to the
old one. The old value survives on site four, on the same row.
-/
namespace Rule30.Quick.LampTwice

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def set (u : Row) (b : Bool) : Row := fun i => if i=5 then b else u i

def Open (u : Row) : Prop := (gate true).fires u ∧ armed u=true

def Pulse (u : Row) : Prop := Open u ∧ u 4≠u 5

variable {x y : Nat} {u : Row}

theorem unchanged (u : Row) : set u (u 5)=u := by
  funext i
  rw [set]
  split
  · next e => rw [e]
  rfl

theorem changed (u : Row) (b : Bool) (e : u 5≠b) : set u b=LampLoop.alter 5 u := by
  have q : b=(!u 5) := by cases b <;> cases g : u 5 <;> simp_all
  funext i
  rw [set,LampLoop.alter,q]

theorem sameGate (u : Row) (b c : Bool) :
    (gate c).fires (set u b) ↔ (gate c).fires u := by
  rw [gate_iff,gate_iff];rfl

theorem sameClock (u : Row) (b : Bool) :
    Pace.clocked.fires (set u b) ↔ Pace.clocked.fires u := by
  rw [Pace.fires,Pace.fires];rfl

private theorem history : ∀ a b c d e f : Bool,
    let p := localRule true a b
    let q := localRule a b c
    let r := localRule b c d
    let s := localRule c d e
    let t := localRule d e f
    localRule true p q=false → localRule p q r=true → localRule q r s=true →
      localRule r s t=t := by decide +kernel

/-- Two local updates suffice to certify the surviving copy. -/
theorem stamp (v : Row) (a : v 0=true) (b : step v 0=true)
    (g : (gate true).fires (step (step v))) (k : step (step v) 3=true) :
    step (step v) 4=step v 5 := by
  obtain ⟨_,p,q⟩ := (gate_iff _ _).mp g
  change localRule (step v 0) (step v 1) (step v 2)=false at p
  have e : step v 1=localRule true (v 1) (v 2) := by
    rw [←a];rfl
  rw [b,e] at p
  change localRule (step v 1) (step v 2) (step v 3)=true at q
  rw [e] at q
  exact history (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) p q k

theorem previous (h : Ready x) (g : Open (run (row x) 7)) :
    run (row x) 7 4=run (row x) 6 5 := by
  have a : run (row x) 5 0=true := by rw [h.partial 5 (by decide),center];rfl
  have b : run (row x) 6 0=true := by rw [h.partial 6 (by decide),center];rfl
  have k := g.2
  rw [armed,logic,Bool.and_eq_true] at k
  exact stamp (run (row x) 5) a b g.1 k.1

private theorem formula : ∀ a b c d : Bool,
    (!localRule true a b && !localRule a b c && localRule b c d) =
      (logic a b d && (b ^^ c)) := by decide +kernel

theorem updated (g : (gate true).fires u) (b : Bool) (e : step (set u b)=row y) :
    Pace.Active y ∧ mark y=(armed u && (u 4 ^^ b)) := by
  obtain ⟨p,q,r⟩ := (gate_iff _ _).mp g
  have s : y.testBit 0=true := by
    change row y 1=true
    rw [←e]
    change localRule (u 0) (u 1) (u 2)=true
    rw [p,q,r];rfl
  have t : y.testBit 1=true := by
    change row y 2=true
    rw [←e]
    change localRule (u 1) (u 2) (u 3)=true
    rw [q,r];rfl
  refine ⟨⟨⟨t.trans s.symm,fun f => Bool.noConfusion (s.symm.trans f)⟩,s⟩,?_⟩
  rw [mark,enable,s,Bool.true_and]
  change (!row y 3 && !row y 4 && row y 5)=_
  rw [←e]
  change (!localRule (u 2) (u 3) (u 4) && !localRule (u 3) (u 4) b &&
    localRule (u 4) b (u 6))=_
  rw [r,formula];rfl

theorem rejoin (h : Ready x) (b : Bool) :
    ∃ y, step (set (run (row x) 7) b)=row y := by
  by_cases q : run (row x) 7 5=b
  · rw [←q,unchanged]
    exact ⟨_,h.pass⟩
  rw [changed _ b q]
  refine ⟨_,LampFifth.pass h 4 (t:=7) (by decide) ?_⟩
  change (sweep x 7 ^^^ 2^4).testBit 0=false
  rw [Nat.testBit_xor,h.at7.1];rfl

theorem read (h : Ready x) (g : (gate true).fires (run (row x) 7)) (b : Bool) :
    let u := run (row x) 7
    ∃ y, step (set u b)=row y ∧ Pace.Active y ∧
      mark y=(armed u && (u 4 ^^ b)) := by
  obtain ⟨y,e⟩ := rejoin h b
  exact ⟨y,e,updated g b e⟩

end Rule30.Quick.LampTwice
