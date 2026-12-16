import Rule30.TagRelayApexRecloseRead

/-! From the first miss, total losses alternate with closed gates
until a report. The exact liveness criterion is a surviving opportunity
on some visit 4+2k. Infinitely many untouched closed gates do not help. -/
namespace Rule30.TagRelay.Apex.Reclose
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Sustain (Faults)
open Rule30.Packet (Has)

def Silent (e : Faults) (k : Nat) := ∀j,j<k → e (4+2*j)=.blank
def Survives (e : Faults) := ∃k,e (4+2*k)≠.blank

variable {x : Row} {i : Nibble} {e : Faults} {k : Nat}

theorem pending (b : Silent e k) :
    state e Busy.start (4+2*k)=5 ∧
    ∀n,n<4+2*k → state e Busy.start n=5 → e n=.blank := by
  induction k with
  | zero =>
    refine ⟨(first e).2,?_⟩
    intro n l h
    have q := (represented (i:=Busy.start) (by decide) e n)
    have a := (wire_labels _ _ (Busy.stays Busy.start (by decide) n) q).2.2 h
    have d := (Busy.onset n).mp a
    omega
  | succ k ih =>
    have a := ih (fun j l => b j (by omega))
    have f := b k (by omega)
    have c := (feedback e (4+2*k) (by omega)).mpr ⟨a.1,f⟩
    have d := opens e (4+2*k+1) (by omega) c
    rw [show 4+2*k.succ=4+2*k+1+1 by omega]
    refine ⟨d,?_⟩
    intro n l h
    rcases (show n<4+2*k ∨ n=4+2*k ∨ n=4+2*k+1 by omega) with p|rfl|rfl
    · exact a.2 n p h
    · exact f
    rw [c] at h
    contradiction

theorem first_report (g : Prepared x Busy.start) (dense : Bool)
    (b : Silent e k) (u : e (4+2*k)≠.blank) :
    report x e dense (visit*(4+2*k)+2104) ∧
    ∀t,t<visit*(4+2*k)+2104 → ¬report x e dense t := by
  obtain ⟨p,q⟩ := pending b
  refine ⟨(exact_time g e dense _).mpr ⟨_,rfl,p,u⟩,?_⟩
  intro t l h
  obtain ⟨n,rfl,a,c⟩ := (exact_time g e dense _).mp h
  exact c (q n (by unfold visit at l;omega) a)

theorem criterion (g : Prepared x Busy.start) (e : Faults) (dense : Bool) :
    (∃t,report x e dense t) ↔ Survives e := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,_,a,c⟩ := (exact_time g e dense _).mp h
    apply Classical.byContradiction
    intro d
    have b : Silent e (n+1) := by
      intro j _
      exact Classical.byContradiction (fun l => d ⟨j,l⟩)
    exact c ((pending b).2 n (by omega) a)
  rintro ⟨m,d⟩
  apply Classical.byContradiction
  intro h
  have all (k : Nat) : Silent e k := by
    induction k with
    | zero => intro j l;omega
    | succ k ih =>
      intro j l
      by_cases q : j=k
      · subst j
        apply Classical.byContradiction
        intro u
        exact h ⟨_,(first_report g dense ih u).1⟩
      exact ih j (by omega)
  exact d (all (m+1) m (by omega))

theorem halting (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (dense : Bool) :
    (∃t,report x e dense t) ↔ Siren.Source.halts (Busy.refer i) ∧ Survives e := by
  have key := (show ∀j : Nibble,Busy.refer j=13 ↔ j=Busy.start by decide +kernel) i
  rw [Siren.Source.halt_iff (Busy.selected h)]
  by_cases b : i=Busy.start
  · subst i
    rw [criterion g,show Busy.refer Busy.start=Siren.start by decide +kernel]
    simp
  constructor
  · rintro ⟨t,r⟩
    exact False.elim (controls g h b e dense t r)
  rintro ⟨r,_⟩
  exact False.elim (b (key.mp r))

theorem physical : ∃enc : Encoding,∀i : Nibble,i∈Busy.seeds → ∀e : Faults,
    (∀n,head (sample (enc.row (Busy.input i)) e n)=(Busy.current i n).tape.take 4 ∧
      (Busy.current i (n+1)).tape=(Busy.current i n).tape.drop 4 ++
        appendant (sample (enc.row (Busy.input i)) e n)) ∧
    (∀dense,(∃t,report (enc.row (Busy.input i)) e dense t) ↔
      Siren.Source.halts (Busy.refer i) ∧ Survives e) := by
  obtain ⟨enc,a⟩ := encoding
  refine ⟨enc,fun i h e => ?_⟩
  have b := a i h
  exact ⟨fun n => ⟨(read b h e n).1,(read b h e n).2.1⟩,halting b h e⟩

/-- The late open attempt and the next autonomous miss differ at the
raw gate. Both still carry four genuine flag cells. -/
theorem missed (g : Prepared x Busy.start) (e : Faults) :
    Has (loop.trial x e 52791) (-784) 4 6 ∧
    loop.trial x e 52791 (-785)=true ∧
    Has (loop.generated x e 3) (-877) 4 0 ∧
    Has (loop.generated x e 4) (-877) 4 6 := by
  have a := active g e 3 (by decide)
  have b := (forwarded g e 3).1
  have c := (forwarded g e 4).1
  rw [(first e).1] at b
  rw [(first e).2] at c
  exact ⟨a.1,a.2.mpr (first e).1,b,c⟩

end Rule30.TagRelay.Apex.Reclose
