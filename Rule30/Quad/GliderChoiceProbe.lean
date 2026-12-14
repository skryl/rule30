import Rule30.Quad.GliderChoicePair

/-! The same pair of rays is monitored every 46 ticks. The two
control samples are complementary. While the marker is absent
neither member changes at the write sample. On arrival exactly
one changes, a neighbouring cell responds, and both return. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Reach Stable)

def address (j : Int) (p : Bool) := j-2753+↑(pos p)

theorem address_eq (j : Int) (p : Bool) : address j p=if p then j-29 else j-41 := by
  cases p <;> simp [address,pos] <;> omega

structure Probe (x : Row) (j : Int) (p z : Bool) : Prop where
  before : x (j-41)=true ∧ x (j-29)=false
  control : frame x 3 (j-3)=(!z) ∧ frame x 10 (j-3)=z
  change : frame x 34 (j-41)=(p || !z) ∧ frame x 34 (j-29)=(p && z)
  reply : frame x 35 (address j p-1)=z
  after : frame x 41 (j-41)=true ∧ frame x 41 (j-29)=false

structure Idle (x : Row) (j : Int) (s : Stream) : Prop where
  card : Block x (j-2753) data 0
  unit : Block x (j-6513) .send 2
  tape : Tape x (j-6513) 40 s
  quiet : Stable x j 44 46

variable {x : Row} {j : Int} {s : Stream} {p : Bool} {t : Nat}

theorem Probe.selected {z : Bool} (h : Probe x j p z) :
    x (address j p)=(!p) ∧ frame x 34 (address j p)=((!p) ^^ z) ∧
    frame x 34 (address j (!p))=p ∧ frame x 41 (address j p)=(!p) := by
  simp only [address_eq]
  cases p <;> simp [h.before.1,h.before.2,h.change.1,h.change.2,h.after.1,h.after.2]

theorem Idle.wait (h : Idle x j s) (ht : t≤46) :
    Has (frame x t) (j-2753) 2753 (tile data t) := by
  have e : Stable x (j-2753+↑data.width) 44 t := by
    rw [data,Kind.width,show j-2753+↑(2753:Nat)=j by omega]
    exact fun i hi => h.quiet i (by omega)
  have u := h.card.wait e (by decide)
  rwa [Nat.zero_add] at u

theorem Idle.probe (h : Idle x j s) (p : Bool) : Probe x j p false := by
  have a := h.card
  constructor
  · rw [show j-41=j-2753+↑(2712:Nat) by omega,show j-29=j-2753+↑(2724:Nat) by omega]
    exact ⟨(a 2712 (by decide)).symm.trans (by decide +kernel),
      (a 2724 (by decide)).symm.trans (by decide +kernel)⟩
  · rw [show j-3=j-2753+↑(2750:Nat) by omega]
    exact ⟨(h.wait (t:=3) (by decide) 2750 (by decide)).symm.trans (by decide +kernel),
      (h.wait (t:=10) (by decide) 2750 (by decide)).symm.trans (by decide +kernel)⟩
  · rw [show j-41=j-2753+↑(2712:Nat) by omega,show j-29=j-2753+↑(2724:Nat) by omega]
    exact ⟨(h.wait (t:=34) (by decide) 2712 (by decide)).symm.trans (by cases p <;> decide +kernel),
      (h.wait (t:=34) (by decide) 2724 (by decide)).symm.trans (by cases p <;> decide +kernel)⟩
  · rw [show address j p-1=j-2753+↑(pos p-1) by unfold address;cases p <;> simp [pos] <;> omega]
    exact (h.wait (t:=35) (by decide) (pos p-1) (by cases p <;> decide)).symm.trans
      (by cases p <;> decide +kernel)
  rw [show j-41=j-2753+↑(2712:Nat) by omega,show j-29=j-2753+↑(2724:Nat) by omega]
  exact ⟨(h.wait (t:=41) (by decide) 2712 (by decide)).symm.trans (by decide +kernel),
    (h.wait (t:=41) (by decide) 2724 (by decide)).symm.trans (by decide +kernel)⟩

theorem pairPath (p : Bool) : Reach (Table.begin true false p) (edge p) := by
  cases p
  · exact fun {_} {_} => pair0Pass
  exact fun {_} {_} => pair1Pass

theorem backPath (p : Bool) : Reach (edge p) (restored p) := by
  cases p
  · exact fun {_} {_} => back0Pass
  exact fun {_} {_} => back1Pass

theorem Read.enter (h : Read x j p true false s) :
    Has x (j-2753) (2753+Table.span p) (Table.begin true false p).raw := by
  have a : Table.Port x (j-2753+2753) p := by rw [Int.sub_add_cancel];exact h.port
  exact Has.append h.bits a

theorem Read.crossing (h : Read x j p true false s) :
    Has (frame x 34) (j-2753) (length p) (edge p).raw := (pairPath p h.enter).2

theorem Read.probe (h : Read x j p true false s) : Probe x j p true := by
  have a := h.crossing
  constructor
  · rw [show j-41=j-2753+↑(2712:Nat) by omega,show j-29=j-2753+↑(2724:Nat) by omega]
    exact ⟨(h.bits 2712 (by decide)).symm.trans (by decide +kernel),
      (h.bits 2724 (by decide)).symm.trans (by decide +kernel)⟩
  · rw [show j-3=j-2753+↑(2750:Nat) by omega]
    exact ⟨(after h.enter 3 (m:=2751) (by cases p <;> decide) 2750 (by decide)).symm.trans
        (by cases p <;> decide +kernel),
      (after h.enter 10 (m:=2751) (by cases p <;> decide) 2750 (by decide)).symm.trans
        (by cases p <;> decide +kernel)⟩
  · rw [show j-41=j-2753+↑(2712:Nat) by omega,show j-29=j-2753+↑(2724:Nat) by omega]
    exact ⟨(a 2712 (by cases p <;> decide)).symm.trans (by cases p <;> decide +kernel),
      (a 2724 (by cases p <;> decide)).symm.trans (by cases p <;> decide +kernel)⟩
  · rw [show address j p-1=j-2753+↑(pos p-1) by unfold address;cases p <;> simp [pos] <;> omega,
      show 35=34+1 by decide,add]
    exact (after a 1 (m:=2725) (by cases p <;> decide) (pos p-1)
      (by cases p <;> decide)).symm.trans (by cases p <;> decide +kernel)
  have b : Has (frame (frame x 34) 7) (j-2753) 2725 (restored p).raw := (backPath p a).2
  rw [show j-41=j-2753+↑(2712:Nat) by omega,show j-29=j-2753+↑(2724:Nat) by omega,
    show 41=34+7 by decide,add]
  exact ⟨(b 2712 (by decide)).symm.trans (by cases p <;> decide +kernel),
    (b 2724 (by decide)).symm.trans (by cases p <;> decide +kernel)⟩

end Rule30.Quad.Glider.Choice
