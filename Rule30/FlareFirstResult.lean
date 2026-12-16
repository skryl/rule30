import Rule30.FlareFirstPanel

/-! Exact classification of first-change sites on Flare. A guaranteed date
means the same first missed beat for every continuation. A sensitive date
may still be followed by a later report. This theorem makes no assumption
about the word east of the known prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First

def Predictable (a : Int) := ∃ t : Nat, ∀ x : Row, Changed x a (38+a) →
  Column.initialPair x t

variable {x y : Row} {a : Int} {z : Int} {t u : Nat} {ms : Moves}

/-- The spatial word arrives at 2a+z. The first consecutive lows at site
2 start two ticks earlier. The second low is exactly the missed high. -/
theorem fixed (l : 20≤a) (e : paths (slot a).val=some (z,t,ms))
    (h : Changed x a (38+a)) :
    -6≤z ∧ z≤5 ∧ first x (2*a+z).toNat ∧
    Column.initialPair x (2*a+z-2).toNat ∧
    Column.Heartbeat.breaks x (2*a+z-1).toNat := by
  obtain ⟨q,b,c⟩ := hit (start h) (alignment a) l e
  have s := q.pair (h.arm (by omega)) (by omega)
  obtain ⟨j,eq,f⟩ := q
  exact ⟨b,c,by rwa [show (2*a+z).toNat=j by omega],s⟩

theorem gap (e : Timed x y t) (b : Armed x (site 0)) (c : Armed y (site 0)) :
    ∃ i, Column.initialPair x i ∧ Column.Heartbeat.breaks x (i+1) ∧
      ∀ j, j<i+11 → ¬Column.initialPair y j := by
  obtain ⟨k,_,v⟩ := (b.exact t).mp e.1
  unfold flightTime at v
  have w : t-2+2=t := by omega
  have z := (Column.time b (t:=t-2)).mpr (by rw [w];exact e.1)
  refine ⟨t-2,z,(Column.Heartbeat.pair_time b).mpr z,?_⟩
  intro j l a'
  exact e.2 (j+2) (by omega) ((Column.time c).mp a').1

/-- An arbitrary common tail and a single change at a+1 witness failure
of a fixed date. The first altered site itself, a, is common to both. -/
theorem other (l : 56≤a) (d : paths (slot a).val=none) (tail : Row) :
    ∃ w : Nat, w<64 ∧
      let x := panel a w tail
      let y := panel a (w ^^^ 2) tail
      Changed x a (38+a) ∧ Changed y a (38+a) ∧ Adjacent x y a ∧
      ∃ i, Column.initialPair x i ∧ Column.Heartbeat.breaks x (i+1) ∧
        ∀ j, j<i+11 → ¬Column.initialPair y j := by
  obtain ⟨w,b,c,f,r,_,k⟩ := sensitive l d tail
  exact ⟨w,b,c,f,r,gap k (c.arm (by omega)) (f.arm (by omega))⟩

theorem classification (l : 56≤a) :
    Predictable a ↔ (paths (slot a).val).isSome=true := by
  cases e : paths (slot a).val with
  | none =>
    constructor
    · rintro ⟨i,u⟩
      obtain ⟨w,_,g,j,_,r,q,_,m⟩ := other l e (fun _ => false)
      have k := ((Column.time (g.arm (by omega))).mp q).unique
        ((Column.time (g.arm (by omega))).mp (u _ g))
      exact (m i (by omega) (u _ j)).elim
    · intro u
      contradiction
  | some v =>
    obtain ⟨z,t,ms⟩ := v
    exact ⟨fun _ => rfl,fun _ => ⟨(2*a+z-2).toNat,fun _ b => (fixed (by omega) e b).2.2.2.1⟩⟩

theorem periodic (l : 56≤a) : Predictable (a+143) ↔ Predictable a := by
  have h : slot (a+143) = slot a := by
    apply Fin.ext
    unfold slot
    dsimp
    omega
  rw [classification (by omega),classification l,h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
