import Rule30.TrackSpoolQuotientDelayCompactPop

/-!
Apply the compacting pulse to a cyclic tag queue. The first two slots
have optional singleton one appendants. A pair of zeros at the start
of the remaining generated tail guarantees two heads in all cases.
The two reread heads physically gate the next two append decisions.
The rest remains represented by higher-order delay digits.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact
open Order (Word)
open HiddenTile.Relay (put)

variable {p : CTS.Program} {i : Fin p.size} {w : Word}

structure Fits (p : CTS.Program) (i : Fin p.size) (w : Word) : Prop where
  one : p.rules i=[true]
  two : p.rules (Tag.next (p:=p) i)=[true]
  fill : ∃v,Tag.writes p (after p i) w=false::false::v

theorem front_tape (h : Fits p i w) (a b : Bool) :
    (Tag.state p i (a::b::w)).tape =
      (a || b)::(a && b)::(Tag.state p i (a::b::w)).tape.drop 2 := by
  obtain ⟨v,y⟩ := h.fill
  have e := Tag.sweep (p:=p) i (a::b::w) []
  rw [List.append_nil,List.nil_append,Tag.writes,Tag.writes,h.one,h.two] at e
  unfold after at y
  rw [y] at e
  rw [Tag.state,e]
  cases a <;> cases b <;> rfl

/-- The two moves are ordinary cyclic tag updates, including their
   command phases and appendants in FIFO order. -/
theorem source (h : Fits p i w) (a b : Bool) :
    let c := Tag.state p i (a::b::w)
    let t := time p i a b w
    let y := run (board p i a b w) t
    let l := loc t
    c.tape=y l::run y 2 (l+2)::c.tape.drop 2 ∧
    (CTS.next (CTS.next c)).phase=after p c.phase ∧
    (CTS.next (CTS.next c)).tape=c.tape.drop 2 ++
      (if run y 1 (l+1) then [] else p.rules c.phase) ++
      (if run y 3 (l+3) then [] else p.rules (Tag.next (p:=p) c.phase)) := by
  have z : Pop (run (board p i a b w) (time p i a b w)) (loc (time p i a b w))
      (a || b) (a && b) := ordinary (t:=time p i a b w) (local_bits p i a b w)
  obtain ⟨r,s,k,f,_⟩ := z
  dsimp only
  rw [r,k,s,f]
  have e : (Tag.state p i (a::b::w)).tape=(a || b)::(a && b)::
    (Tag.state p i (a::b::w)).tape.drop 2 := front_tape h a b
  refine ⟨e,?_⟩
  generalize Tag.state p i (a::b::w)=c at e ⊢
  let rest := c.tape.drop 2
  change c.tape=(a || b)::(a && b)::rest at e
  change _ ∧ _=rest ++ _ ++ _
  obtain ⟨j,u⟩ := c
  change u=_ at e
  cases a <;> cases b <;> simp [CTS.next,after,Tag.next,e]

theorem feedback (h : Fits p i w) (a b : Bool) :
    let c := Tag.state p i (a::b::w)
    let t := time p i a b w
    let y := run (board p i a b w) t
    let l := loc t
    y (l-1)=run y 2 (l+2) ∧
    y (l+2)=(y l ^^ y (l-1)) ∧
    c.tape=y l::y (l-1)::c.tape.drop 2 ∧
    ∀d : Bool,Pop (put y l d) l d (d ^^ y (l+2)) := by
  have z : HiddenTile.Strip (run (board p i a b w) (time p i a b w))
      (↑(time p i a b w)-12) 12 (cells a b) := local_bits p i a b w
  obtain ⟨r,s,f⟩ := lanes z
  dsimp only
  rw [r,s,f,(ordinary z).2.2.1]
  exact ⟨rfl,by cases a <;> cases b <;> rfl,front_tape h a b,pop z⟩

end Rule30.TrackSpool.Quotient.Delay.Compact
