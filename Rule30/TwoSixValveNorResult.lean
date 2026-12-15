import Rule30.TwoSixValveNorReady

/-!
A single procedure on a binary Rule 30 trajectory. The two
lengths determine the entire interconnection schedule. Each
logical operation uses the same five first-equality transfers.
Addresses, carry dividers and the sequencer remain external.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Ray (Table)
open Ray.Field (Board Calibrated)
variable {m d k l a b n : Nat} {x : Row} {s : Board} {w : List Bool}

def observe (x : Row) (n : Nat) :=
  ∃ m d b, At x m d n b ∧ High ⟨x,16+total m d⟩ m d n b

def signals (x : Row) := ∃ n, observe x n

theorem launch (h : Calibrated s) (w : List Bool) (m d n : Nat) :
    ∃ b, Launch s w m d n b := by
  obtain ⟨u,l⟩ := Track.load h w (total m d)
  obtain ⟨t,g⟩ := (prime m).run h (blank_valid m d) u.now
  obtain ⟨b,y⟩ := run h m d t n
  exact ⟨b,u,t,l,g,y⟩

theorem Launch.unique (t : Launch s w m d n a) (u : Launch s w m d n b) : a=b := by
  obtain ⟨_,_,l,r,y⟩ := t
  obtain ⟨_,_,v,q,z⟩ := u
  rw [←l.unique v] at q
  rw [←r.unique q] at z
  exact y.unique z

theorem At.unique (t : At x m d n a) (u : At x k l n b) : m=k ∧ d=l ∧ a=b := by
  obtain ⟨rfl,rfl⟩ := t.1.unique u.1
  exact ⟨rfl,rfl,t.2.unique u.2⟩

theorem Launch.correct (h : Calibrated s) (p : Table m) (c : Ray.State m)
    (t : Launch s (input p c) m (Finite.initial c).2.length n b) :
    High s m (Finite.initial c).2.length n b ↔
      Two.stopped p (iterateSource (Two.step p) c n) := by
  rw [t.high h]
  obtain ⟨_,_,l,r,y⟩ := t
  exact y.correct h p c (Six.width ..) (primed h p _ (loaded h p _ l) r)

theorem available (p : Table m) (c : Ray.State m) (n : Nat) :
    ∃ b, At (Loader.encoder.row (input p c)) m (Finite.initial c).2.length n b := by
  obtain ⟨b,t⟩ := launch (Loader.calibrated (input p c)) (input p c)
    m (Finite.initial c).2.length n
  exact ⟨b,(at_key p _ _ _).mpr t⟩

theorem correct (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (Loader.encoder.row (input p c)) n ↔
      Two.stopped p (iterateSource (Two.step p) c n) := by
  obtain ⟨b,t⟩ := available p c n
  have g := (at_key p _ _ _).mp t
  have u : (⟨Loader.encoder.row (input p c),16+total m (Finite.initial c).2.length⟩ : Board)=
      Loader.seed (key p (Finite.initial c)) := by
    rw [Loader.physical,←length p (Finite.initial c)]
    rfl
  rw [←g.correct (Loader.calibrated _) p c,←u]
  constructor
  · rintro ⟨_,_,_,f,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := t.unique f
    exact e
  exact fun e => ⟨_,_,_,t,e⟩

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      signals (Loader.encoder.row (input p c)) := by
  exact exists_congr (fun n => (correct p c n).symm)

end Rule30.Two.Six.Valve.Nor.Register
