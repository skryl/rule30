import Rule30.CompassBellCrestRelayMarker

/-!
Two different lengths cannot give the same live row. If an orbit
has already outlasted every possible first alarm, the terminal
shield persists, and its nine cells distinguish it from an intact
periodic background at every phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Pulse (Word)
open Center.Reverse (word)

def Signed (w : Word) :=
  Socket (board w) (9+22*size w) ∧ board w (terminal (9+22*size w))=true

def Live (w : Word) (t : Nat) :=
  Form w ∧ ∀ j<t, ¬lit (run (board w) j)

variable {x : Row} {w v : Word} {t u : Nat}

theorem outlasts (f : Form w) (e : ∀ j≤40+572*size w, ¬lit (run (board w) j)) :
    Signed w := by
  obtain ⟨b,v,c,rfl⟩ := f
  rcases alternatives b (v++[c]) with ⟨p,h⟩|⟨i,h⟩
  · subst b
    exact remains v c h
  have a := within h
  rw [List.length_append,List.length_singleton] at a
  exact False.elim (e _ (by rw [scale];omega) (fired b v c h).1)

theorem Signed.band (a : Signed w) (t : Nat) :
    Band (run (board w) t) (capAt (size w)) (18+39*↑(t%11)) 9 (shield (t%11)) :=
  a.1.protected a.2 t

private def wall (k : Nat) : Row := fun j => bit (18+39*↑k+j)

private theorem different (k : Fin 11) :
    (shield k.val).testBit (word (wall k.val) 0 9)=false := by
  decide +revert +kernel

private theorem signs (a : Signed w) (b : Signed v)
    (h : run (board w) t=run (board v) u) (l : size w<size v) : False := by
  have z := separation h
  have := geometry (size w)
  have := geometry (size v)
  have g := a.band t
  have p := (b.band u).1
  rw [←h] at p
  have s : word (run (board w) t) (capAt (size w)) 9=word (wall (t%11)) 0 9 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : j<9
    · rw [Center.word_bit _ _ e,Center.word_bit _ _ e,p _ (by omega),wall]
      exact same (by omega)
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ 9) q),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ 9) q)]
  have y := g.2
  rw [s] at y
  exact Bool.false_ne_true ((different ⟨t%11,by omega⟩).symm.trans y)

private theorem cannot (a : Live w t) (b : Live v u)
    (h : run (board w) t=run (board v) u) (l : size w<size v) : False := by
  have e := late h l
  have p := outlasts a.1 (fun j k => a.2 _ (by omega))
  have q : Signed v := by
    apply outlasts b.1
    intro j _
    by_cases f : j<u
    · exact b.2 _ f
    rw [show j=u+(j-u) by omega,run_add,←h,←run_add]
    exact fun m => p.1.silent p.2 ⟨_,m⟩
  exact signs p q h l

theorem resolved (a : Live w t) (b : Live v u) (h : run (board w) t=run (board v) u) :
    size w=size v ∧ t=u ∧ board w=board v := by
  have e : size w=size v := by
    rcases Nat.lt_trichotomy (size w) (size v) with l|l|l
    · exact False.elim (cannot a b h l)
    · exact l
    exact False.elim (cannot b a h.symm l)
  have d := separation h
  rw [e] at d
  have f : t=u := by omega
  subst u
  exact ⟨e,rfl,back (marker w) (by rw [e];exact marker v) h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
