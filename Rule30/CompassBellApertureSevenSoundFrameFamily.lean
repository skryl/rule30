import Rule30.CompassBellApertureSevenSoundFrameTraces

/-! With one fixed reference and tap ray, every binary prefix
of length p supplies a different launch time and break time.
Both active companions come from that same frame shift. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open SparseTag

variable (xs : Bits) (n : Nat)

theorem epochAt :
    first xs n+2210*stages xs=Shell.date (start xs.length n) 0 := by
  have a := timing (fits xs n) 0
  rw [Nat.add_zero] at a
  exact a

theorem uniqueDate {ys : Bits} (l : xs.length=ys.length)
    (e : opening xs n=opening ys n ∨ first xs n=first ys n) : xs=ys := by
  have h : opening xs n=opening ys n := by
    rcases e with h|h
    · exact h
    have a := fits xs n
    have b := epochAt xs n
    rw [l] at a b
    have c := fits ys n
    have d := epochAt ys n
    omega
  rw [mark,mark] at h
  exact Later.uniqueDate xs n l (Nat.eq_of_mul_eq_mul_left (by decide : 0<6929) h)

theorem complete (b : Bool) :
    let c := clock xs n b
    let w := Tide.raw xs n b
    let x := code.row w
    let p := xs.length
    let t := opening xs n
    w.length=Tide.size p n ∧ (code.data w).length=length p n ∧
    c.P=2^35*6929 ∧ c.E=Tide.entry xs n b ∧
    c.tap (Later.count p n)=bare p n ∧
    x=Ruler.frame (installed p n b).physical (delay xs) ∧
    run x t (bare p n+↑t)=b ∧ (Two.alarm.eventually x ↔ b=true) := by
  dsimp only
  rw [Tide.length,footprint,(correct _ _ _).trans (Tide.source _ _ _),encoded]
  refine ⟨rfl,rfl,(pace xs n b).trans periodEq,literal xs n b,unique xs n b,rfl,?_,Iff.rfl⟩
  rw [bare,port]
  exact (signal xs n b).2

theorem family (p : Nat) :
    let k := Tide.index p n
    ∃f : Fin (2^p) → Bits,
      (∀i,(f i).length=p) ∧
      (∀i b,let w := Tide.raw (f i) n b
            let x := code.row w
            let c := clock (f i) n b
            let u := opening (f i) n
            w.length=Tide.size p n ∧ (code.data w).length=length p n ∧
            c.P=2^35*6929 ∧ c.E=Tide.entry (f i) n b ∧
            c.tap (Later.count p n)=bare p n ∧
            x=Ruler.frame (installed p n b).physical (delay (f i)) ∧
            run x u (bare p n+↑u)=b ∧ (Two.alarm.eventually x ↔ b=true)) ∧
      (∀i,let x := code.row (Tide.raw (f i) n true)
          let q := Extended.pair (f i) n
          let u := opening (f i) n
          let F := first (f i) n
          6929*q.start true k=u ∧ u<F ∧
            F+98<6929*q.start true (k+1) ∧ Break x F ∧ Two.Both x (F+98) ∧
            Two.QuietBoth (edited (f i) n true) u) ∧
      (∀i j,opening (f i) n=opening (f j) n ∨ first (f i) n=first (f j) n → i=j) ∧
      ∀i j b c u,run (code.row (Tide.raw (f i) n b)) u=
        run (code.row (Tide.raw (f j) n c)) u → i=j ∧ b=c := by
  let f (i : Fin (2^p)) := Later.bits p i.val
  have z (i : Fin (2^p)) : (f i).length=p := Later.bitLength _ _
  have g (i j : Fin (2^p)) (e : f i=f j) : i=j :=
    Fin.ext (Later.bitUnique _ _ _ i.isLt j.isLt e)
  refine ⟨f,z,?_,?_,?_,?_⟩
  · intro i b
    have a := complete (f i) n b
    dsimp only at a
    rw [z] at a
    exact a
  · intro i
    obtain ⟨_,_,_,_,_,u,a,b,_,_,h,v,_,_,_,m,_⟩ := traces (f i) n
    rw [z] at u b
    exact ⟨u,a,b,h,v,m⟩
  · exact fun i j e => g i j (uniqueDate _ n ((z i).trans (z j).symm) e)
  intro i j b c u e
  have a := recognize ((z i).trans (z j).symm) e
  exact ⟨g _ _ a.1,a.2⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
