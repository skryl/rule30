import Rule30.Quad.GliderChoiceProbe

/-! A countdown in units of 46 ticks. Each positive test leaves
the two-cell memory, transfer and entire remaining program ready
for another test. At zero the next lookup runs. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Stable Port)

structure Deck (x : Row) (j : Int) (s : Stream) : Prop where
  card : Block x (j-2753) data 0
  unit : Block x (j-6513) .send 2
  tape : Tape x (j-6513) 40 s

structure Pending (x : Row) (j : Int) (p : Bool) (n : Nat) (s : Stream) : Prop where
  deck : Deck x j s
  quiet : Stable x j 44 (46*n)
  arrival : Port (frame x (46*n)) j p

variable {x : Row} {j : Int} {s : Stream} {p : Bool} {t i n : Nat}

theorem Deck.keep {y : Row} (h : Deck x j s) (e : Courier.Below y x j) :
    Deck y j s :=
  ⟨h.card.keep (e.mono (by rw [data,Kind.width];omega)),
    h.unit.keep (e.mono (by rw [Kind.width];omega)),h.tape.keep (e.mono (by omega))⟩

theorem Deck.read (h : Deck x j s) (a : Port x j p) : Read x j p true false s :=
  ⟨a,h.card.read.replace (Nat.le_refl _) (by decide +kernel),h.unit,h.tape⟩

theorem Deck.wait (h : Deck x j s) (g : Stable x j 44 t) (e : t%46=0) :
    Deck (frame x t) j s := by
  rw [show j=j-2753+↑data.width by rw [data,Kind.width];omega] at g
  have z := h.card.stable g (by decide)
  rw [show j-2753=j-6513+↑Kind.send.width by rw [Kind.width];omega] at z
  have f := h.unit.stable z (by decide)
  exact ⟨(h.card.wait g (by decide)).align (by omega),
    (h.unit.wait z (by decide)).align (by omega),
    (h.tape.wait f (by decide)).align (by omega)⟩

theorem Idle.ready (h : Idle x j s) : Deck (frame x 46) j s :=
  (Deck.mk h.card h.unit h.tape).wait h.quiet (by decide)

theorem Pending.skip (h : Pending x j p n s) (e : i≤n) :
    Pending (frame x (46*i)) j p (n-i) s := by
  refine ⟨h.deck.wait (fun k hk => h.quiet k (by omega)) (by omega),?_,?_⟩
  · intro k hk
    rw [←add,Table.line_eq (s:=44+(46*i+k)) (by omega)]
    exact h.quiet _ (by omega)
  rw [←add,show 46*i+46*(n-i)=46*n by omega]
  exact h.arrival

theorem Pending.idle (h : Pending x j p n s) (e : 0<n) : Idle x j s :=
  ⟨h.deck.card,h.deck.unit,h.deck.tape,fun k hk => h.quiet k (by omega)⟩

theorem Pending.active (h : Pending x j p n s) :
    Read (frame x (46*n)) j p true false s :=
  (h.deck.wait h.quiet (by omega)).read h.arrival

theorem Pending.visit (h : Pending x j p n s) (e : i≤n) :
    Probe (frame x (46*i)) j p (i==n) := by
  by_cases a : i=n
  · simpa only [a,beq_self_eq_true] using h.active.probe
  rw [show (i==n)=false by simp [a]]
  exact ((h.skip e).idle (by omega)).probe _

end Rule30.Quad.Glider.Choice
