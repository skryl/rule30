import Rule30.CompassSwingPair

/-!
A positive head token is the first strictly longer blank run
when its elapsed strobe count is one modulo seven. A one-bit
latch remembers the last token. Neither count parity nor a
marked slot is used by this output test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (Film Cursor Read Chase Place blank clear)
open Plan (Target)
open ForwardSlice (Device device)
open Siren (target)
open CTS (Config next)
open Pulse (Word)

def Token (L : Film) (x : State) (t : Nat) :=
  ∃ a, Read L x.point (some true) a ∧ t=a.time

def PairReport (size d : Nat) (x : Row) (m t : Nat) (r : Int) :=
  let L := Queue.Echo.rows d x
  let q := ForwardTandem.load size d x
  ∃ y z f s, Prefix L q m y ∧ Token L y s ∧ Step L q y f z ∧
    Token L z t ∧ r=z.point.ray

def PairAlarm (size d : Nat) (x : Row) := ∃ m t r, PairReport size d x m t r
def Twin (p : Target) (w : Word) :=
  PairReport (target p).prog.size (width p) (Siren.input p w)

variable {p : Target} {c : Config (target p).prog} {w : Word}
variable {L : Film} {x : State} {i : Int} {s t m : Nat}

theorem history {a b : Place} (g : Chase L i none a b) :
    b.phase.val%7=(a.phase.val+(b.lead-a.lead))%7 ∧
      ∀ u, a.lead<u → u<b.lead → blank (L u) i=false := by
  induction g with
  | stop z =>
    simp only [ForwardTandem.advance]
    constructor
    · omega
    intro _ _ _;omega
  | @step a b h d ih =>
    have k := d.later.1
    simp only [ForwardTandem.advance] at ih k
    constructor
    · omega
    intro u lo hi
    by_cases e : u=a.lead+1
    · rw [e];exact h
    exact ih.2 u (by omega) hi

theorem Token.contact (g : Token L x t) :
    x.point.time<t ∧ (t-x.point.time)%7=1 ∧ blank (L t) x.point.ray=true ∧
    ∀ u, x.point.time<u → u<t → blank (L u) x.point.ray=false := by
  obtain ⟨a,h,rfl⟩ := g
  cases h with
  | one b =>
    obtain ⟨i,f,_,k⟩ := b
    obtain ⟨e,h⟩ := history f
    exact ⟨f.later.1,by simpa using e.symm.trans k.symm,f.later.2.2.2,h⟩

theorem Tracks.token (h : Tracks p L x c) :
    (∃ t, Token L x t) ↔ c.tape.head?=some true := by
  obtain ⟨_,_,_,u⟩ := h
  cases e : c.tape with
  | nil =>
    rw [e] at u
    obtain ⟨_,z,_⟩ := ForwardTandem.vacant u
    constructor
    · rintro ⟨_,_,f,_⟩
      exact (z.unique f).1
    intro h;contradiction
  | cons b w =>
    rw [e] at u
    obtain ⟨a,z,_⟩ := ForwardTandem.pop u
    constructor
    · rintro ⟨_,_,f,_⟩
      exact (z.unique f).1
    intro g
    obtain rfl := Option.some.inj g
    exact ⟨_,a,z,rfl⟩

theorem twin (p : Target) (w : Word) (m t : Nat) (r : Int) :
    Twin p w m t r ↔
      let L := film p w
      let q := device (target p).prog
      ∃ y z f s, Prefix L q m y ∧ Token L y s ∧ Step L q y f z ∧
        Token L z t ∧ r=z.point.ray := by
  have e : ForwardTandem.load (target p).prog.size (width p) (Siren.input p w)=
      device (target p).prog := ForwardTandem.loaded (target p).prog (Siren.encode w)
  simp only [Twin,PairReport,e,film]

end Rule30.Rotor.Front.Pair.Compass.Swing
