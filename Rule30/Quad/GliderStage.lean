import Rule30.Quad.GliderRun

/-! A command record followed by a separate target record. The former
has fixed width 255. The latter has two spellings, with widths 268
and 242. In the inactive machine a shared period-46 signal feeds
both spellings. All phases below count ticks from the arrival of the
command pulse. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

def token : Nat := 0x4a37c8

def lead : Nat :=
  0x7b2d93056a10c8fe0631aa33f79bafab26898373ef4076e00ee45a0e60b7e555

def guide (t : Nat) :=
  evolve (join 1 255 lead (Hidden.code false)) (t%46)

def sync (t : Nat) := guide (181+t) &&& 3

def command : Bool → Nat
  | false => 0x7aa8b8fe8fe3d091164e55cce54e615421742ec6d8ce24e902ad2ac99545d61a
  | true => 0x63d50b9c63333bdeabdad3f926a8c6f9e92ee77680531059e3a1fa833b55a2a

def target : Bool → Nat
  | false => 0xc816bc1aced3917c1a5956e915d7b1f5b6c4440a3cb2a6ab790c580d6cfe27877d5
  | true => 0x1abe8d146f597f675ac2769af95ddcc31a39e0deae45216d0a8a6b6124ad2

def size (d : Bool) : Nat := if d then 242 else 268

def span (d : Bool) := size d+255

def duration (d : Bool) : Nat := if d then 375 else 390

def phase (d : Bool) : Nat := if d then 39 else 24

def raw (p d : Bool) := join 1 (size d) (target d) (command p)

def stage (p d : Bool) (t : Nat) :=
  evolve (join 1 (span d) (raw p d) (guide 181)) (t%46)

def Clear (x : Row) (j : Int) (r t : Nat) :=
  ∀ s<t,Has (frame x s) j 2 (sync (r+s))

def Feed (x : Row) (j : Int) (r : Nat) :=
  ∀ s : Nat,Has (frame x s) j 2 (sync (r+s))

def Port (x : Row) (j : Int) : Bool → Prop
  | false => Feed x j 0
  | true => Has x j 23 token

variable {r u t v : Nat} {j : Int} {p d : Bool} {x : Row}

theorem elapsed (d : Bool) : phase d+duration d=414 := by cases d <;> rfl

theorem length (d : Bool) : span d+span (!d)=1020 := by cases d <;> rfl

theorem pairTime (d : Bool) : duration d+duration (!d)=765 := by cases d <;> rfl

theorem pairPhase (d : Bool) : phase d+phase (!d)=63 := by cases d <;> rfl

theorem sync_eq (h : r%46=u%46) : sync r=sync u := by
  unfold sync guide
  rw [Nat.add_mod 181 r,Nat.add_mod 181 u,h]

theorem stage_eq (p d : Bool) (h : r%46=u%46) : stage p d r=stage p d u := by
  unfold stage;rw [h]

theorem Clear.append (h : Clear x j r t) (k : Clear (frame x t) j (r+t) v) :
    Clear x j r (t+v) := by
  intro s hs
  by_cases a : s<t
  · exact h s a
  rw [show s=t+(s-t) by omega,add,←Nat.add_assoc]
  exact k _ (by omega)

private theorem initialCheck (p d : Bool) :
    agree (span d) (stage p d 0) (raw p d)=true ∧
    (command p).testBit 254=(!p) ∧ (target d).testBit (size d-1)=(!d) := by
  decide +revert +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem periodCheck (p d : Bool) (i : Fin 46) :
    agree 2 (stage p d i.val) (sync (phase d+i.val))=true ∧
    agree (span d) (update 1 (join 1 (span d) (stage p d i.val) (sync i.val)))
      (stage p d (i.val+1))=true := by
  decide +revert +kernel

theorem initial (h : Has x j (span d) (stage p d 0)) : Has x j (span d) (raw p d) :=
  h.replace (Nat.le_refl _) (initialCheck p d).1

theorem fields (h : Has x j (span d) (stage p d 0)) :
    Has x j (size d) (target d) ∧ Has x (j+size d) 255 (command p) := by
  exact (initial h).split

theorem stored (h : Has x j (span d) (stage p d 0)) :
    x (j+size d+254)=(!p) ∧ x (j+size d-1)=(!d) := by
  have a := fields h
  have k : 0<size d := by cases d <;> decide
  rw [show j+size d-1=j+↑(size d-1:Nat) by omega]
  exact ⟨(a.2 254 (by decide)).symm.trans (initialCheck p d).2.1,
    (a.1 (size d-1) (by omega)).symm.trans (initialCheck p d).2.2⟩

theorem edge (h : Has x j (span d) (stage p d r)) : Has x j 2 (sync (phase d+r)) := by
  apply h.replace (by unfold span;omega)
  have a := (periodCheck p d ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  rw [sync_eq (r:=phase d+r%46) (u:=phase d+r) (by rw [Nat.add_mod_mod])] at a
  simpa only [stage,Nat.mod_mod] using a

theorem stepStage (h : Has x j (span d) (stage p d r))
    (k : Has x (j+span d) 2 (sync r)) :
    Has (frame x 1) j (span d) (stage p d (r+1)) := by
  apply (after (h.append k) 1 (m:=span d) (by omega)).replace (Nat.le_refl _)
  have a := (periodCheck p d ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  rw [sync_eq (r:=r%46) (u:=r) (Nat.mod_mod _ _)] at a
  simpa only [stage,Nat.mod_mod,Nat.mod_add_mod,evolve] using a

theorem still (h : Has x j (span d) (stage p d 0))
    (k : Feed x (j+span d) 0) (t : Nat) :
    Has (frame x t) j (span d) (stage p d t) := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add]
    have a := k t
    rw [Nat.zero_add] at a
    exact stepStage ih a

end Rule30.Quad.Glider.Transfer
