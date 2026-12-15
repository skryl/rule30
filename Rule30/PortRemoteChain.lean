import Rule30.PortRemoteRelay
import Rule30.PortRemoteEdit

/-!
Read the remote answer as the very first destination of a sequence
of HeadMux writes. Only the first 24 rays per prepared command are
needed. This allows a finite patch with two blank backgrounds.
-/
namespace Rule30.PortWrite.Remote.Relay
open Routing PhaseReader
open HeadMux (Card writeA writeB next)

/-- A finite command prefix, with one zero and a raw selector on its right. -/
structure Start (x : Row) (ds : List Card) (p : Bool) : Prop where
  zero : x 0=false
  input : x 1=p
  commands : Op.Pins x (24*ds.length) (HeadMux.tape ds)

/-- A write and the next address. Sites are relative to site −15 of
the physical row at the time of the remote read. -/
structure Event (x : Row) (i : Nat) (v : Card) (p : Bool) : Prop where
  oldA : run x (16*i) (-17-8*i) = v.a
  oldB : run x (16*i) (-19-8*i) = v.b
  readA : run x (16*i+9) (-8-8*i) = v.a
  readB : run x (16*i+9) (-10-8*i) = v.b
  newA : run x (16*i+12) (-5-8*i) = writeA v.a p
  newB : run x (16*i+12) (-7-8*i) = writeB v.b p
  used : run x (16*i+12) (-6-8*i) = p
  sent : run x (16*i+16) (-7-8*i) = next v p

variable {x : Row} {ds : List Card} {a b c d p : Bool} {i : Nat} {v : Card}

/-- Complete the unused part of the tape for the existing infinite
HeadMux theorem. No cell in the physical machine is replaced. -/
private def complete (x : Row) (ds : List Card) : Row :=
  fun i => if i < -↑(24*ds.length:Nat) then HeadMux.tape ds i else x i

private theorem Start.loaded (h : Start x ds p) :
    HeadMux.Loaded (complete x ds) p ds := by
  constructor
  · intro j hj
    change j<2 at hj
    rw [complete,if_neg (by omega)]
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero,h.zero]
      cases p <;> decide
    rw [Int.natCast_one,Int.zero_add,h.input]
    cases p <;> decide
  intro j hj
  rw [complete]
  split
  · rfl
  exact h.commands _ (by omega) hj

private theorem same (x : Row) (ds : List Card) (t : Nat) (j : Int)
    (lo : -↑(24*ds.length:Nat)≤j-t) :
    run x t j = run (complete x ds) t j := by
  apply light_cone
  intro k hk _
  exact (if_neg (by omega)).symm

theorem loaded_event (h : HeadMux.Loaded x p ds) (i : Nat) :
    Event x i (HeadMux.card ds i) (HeadMux.address p ds i) := by
  have q := h.run i
  have u := (HeadMux.supply q.rest).1
  have f := HeadMux.old u
  have g := HeadMux.reread u q.marker
  have w := q.send.stored.read
  have r := q.step.marker.read.2
  unfold HeadMux.reads at f g w
  simp only [HeadMux.physical] at f g w r
  exact ⟨f.1,f.2,g.1,g.2,w.1.1,w.1.2,w.2,r⟩

theorem Start.run (h : Start x ds p) (i : Nat) (hi : i<ds.length) :
    Event x i (HeadMux.card ds i) (HeadMux.address p ds i) := by
  have q := loaded_event h.loaded i
  constructor
  all_goals rw [same x ds _ _ (by omega)]
  exact q.oldA
  exact q.oldB
  exact q.readA
  exact q.readB
  exact q.newA
  exact q.newB
  exact q.used
  exact q.sent

/-- The new address reads the selected post-write cell. -/
theorem Event.reuse (h : Event x i v p) :
    run x (16*i+16) (-7-8*i) =
      if run x (16*i+12) (-6-8*i) then run x (16*i+12) (-7-8*i)
      else run x (16*i+12) (-5-8*i) := by
  rw [h.sent,h.used,h.newA,h.newB]
  rfl

/-- A single altered address swaps the two writes without changing the
program, either old value, or any record in the unread field. -/
theorem Start.swapped (h : Start x ds p) : Start (toggle x 1) ds (!p) := by
  refine ⟨by simp [toggle,h.zero],by simp [toggle,h.input],?_⟩
  intro j lo hi
  rw [toggle,if_neg (by omega)]
  exact h.commands j lo hi

theorem handoff (ds : List Card) (a b c d : Bool) :
    Start (board ds a b c d) ds (result a b c d) :=
  ⟨(prepared ds a b c d).1,(selected ds a b c d).2,(prepared ds a b c d).2⟩

theorem chain (ds : List Card) (a b c d : Bool) (i : Nat) (hi : i<ds.length) :
    Event (board ds a b c d) i (HeadMux.card ds i)
      (HeadMux.address (result a b c d) ds i) :=
  (handoff ds a b c d).run i hi

theorem site (ds : List Card) (a b c d : Bool) (t : Nat) (i : Int) :
    run (board ds a b c d) t i =
      run (seed ds a b c d) (delay ds+98+t) (-15+i) := by
  rw [board,PhaseReader.shift,← run_add]

/-- This is a comparison at one physical cell after the remote read. -/
theorem steer (ds : List Card) (a b c d : Bool) (v : Card) :
    let cs := v::ds
    let r := board cs a b c d
    let q := result a b c d
    Event r 0 v q ∧ Event (toggle r 1) 0 v (!q) := by
  have h := handoff (v::ds) a b c d
  exact ⟨h.run 0 (by simp),h.swapped.run 0 (by simp)⟩

/-- The bit read from the changed record is the control input to
the following pair of writes. The unselected bit of that pair survives. -/
theorem successor (ds : List Card) (a b c d : Bool) (i : Nat) (hi : i+1<ds.length) :
    let y := board ds a b c d
    let send := if run y (16*i+12) (-6-8*i) then run y (16*i+12) (-7-8*i)
      else run y (16*i+12) (-5-8*i)
    run y (16*i+28) (-13-8*i) = (run y (16*i+16) (-25-8*i) ^^ !send) ∧
    run y (16*i+28) (-15-8*i) = (run y (16*i+16) (-27-8*i) ^^ send) := by
  have h := chain ds a b c d i (by omega)
  have k := chain ds a b c d (i+1) hi
  dsimp only
  rw [← h.reuse,h.sent,show 16*i+28=16*(i+1)+12 by omega,
      show 16*i+16=16*(i+1) by omega,
      show (-13:Int)-8*i = -5-8*↑(i+1:Nat) by omega,
      show (-15:Int)-8*i = -7-8*↑(i+1:Nat) by omega,
      show (-25:Int)-8*i = -17-8*↑(i+1:Nat) by omega,
      show (-27:Int)-8*i = -19-8*↑(i+1:Nat) by omega,
      k.newA,k.newB,k.oldA,k.oldB,HeadMux.address]
  exact ⟨rfl,rfl⟩

/-- The physical triple at a write, in increasing site order at
offsets 5, 6 and 7, consists of the second bit, address and first bit. -/
theorem written_site (ds : List Card) (a b c d : Bool) (i : Nat) (j : Int) :
    HeadMux.packet (board ds a b c d) i j =
      run (seed ds a b c d) (delay ds+98+(16*i+12)) (j-27-8*i) := by
  rw [HeadMux.packet,HeadMux.physical,site]
  congr 1
  omega

/-- Even arbitrary substitutions in the write triple preserve the
whole prepared program still to be read. -/
theorem Start.resume (h : Start x ds p) (i : Nat) (hi : i<ds.length) (u w q : Bool) :
    Start (front (HeadMux.put (HeadMux.packet x i) u w q) 4)
      (ds.drop (i+1)) (HeadMux.choose u w q) := by
  have loaded := (((h.loaded.run i).send.edit u w q).consume)
  rw [List.tail_drop] at loaded
  have eq (j : Int) (lo : -↑(24*(ds.drop (i+1)).length:Nat)≤j) :
      front (HeadMux.put (HeadMux.packet x i) u w q) 4 j =
        front (HeadMux.put (HeadMux.packet (complete x ds) i) u w q) 4 j := by
    rw [List.length_drop] at lo
    apply light_cone
    intro k hk _
    simp only [HeadMux.put,HeadMux.packet,HeadMux.physical]
    rw [same x ds (16*i+12) _ (by omega)]
  refine ⟨(eq 0 (by omega)).trans loaded.marker.read.1,
          (eq 1 (by omega)).trans loaded.marker.read.2,?_⟩
  intro j lo neg
  exact (eq j lo).trans (loaded.rest j neg)

private theorem putA (y : Row) :
    HeadMux.put y (!y 7) (y 5) (y 6)=toggle y 7 := by
  funext j
  simp only [HeadMux.put,toggle]
  split
  · subst j;rfl
  split
  · subst j;rfl
  split
  · subst j;rfl
  rfl

private theorem putB (y : Row) :
    HeadMux.put y (y 7) (!y 5) (y 6)=toggle y 5 := by
  funext j
  simp only [HeadMux.put,toggle]
  split
  · subst j;rfl
  split
  · subst j;rfl
  split
  · subst j;rfl
  rfl

/-- In separate copies toggle the just-written bit or its partner.
Only the chosen write reverses the next address. Both copies retain
the same two operand values at the next command. -/
theorem control_next (ds : List Card) (a b c d : Bool) (i : Nat) (hi : i+1<ds.length) :
    let y := HeadMux.packet (board ds a b c d) i
    let out := if y 6 then y 5 else y 7
    let selected := if y 6 then (5:Int) else 7
    let other := if y 6 then (7:Int) else 5
    Event (front (toggle y selected) 4) 0 (HeadMux.card ds (i+1)) (!out) ∧
    Event (front (toggle y other) 4) 0 (HeadMux.card ds (i+1)) out := by
  let y := HeadMux.packet (board ds a b c d) i
  have h := handoff ds a b c d
  have f := h.resume i (by omega) (!y 7) (y 5) (y 6)
  have g := h.resume i (by omega) (y 7) (!y 5) (y 6)
  rw [show HeadMux.packet (board ds a b c d) i=y from rfl,putA] at f
  rw [show HeadMux.packet (board ds a b c d) i=y from rfl,putB] at g
  have more : 0<(ds.drop (i+1)).length := by rw [List.length_drop];omega
  have l := f.run 0 more
  have r := g.run 0 more
  have card : HeadMux.card (ds.drop (i+1)) 0=HeadMux.card ds (i+1) := by
    simp [HeadMux.card]
  rw [card,HeadMux.address,HeadMux.choose] at l r
  dsimp only
  rw [show HeadMux.packet (board ds a b c d) i=y from rfl]
  cases sw : y 6 <;> simp only [sw, Bool.false_eq_true, ↓reduceIte] at l r ⊢
  · exact ⟨l,r⟩
  exact ⟨r,l⟩

end Rule30.PortWrite.Remote.Relay
