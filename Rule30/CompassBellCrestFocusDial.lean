import Rule30.CompassBellCrestFocusLink

/-!
The selector for the moving bit is itself present in the row.
Sites minus five to zero determine the tick, even after changing
the sending site. Tick twelve tolerates either value at zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire

def digit : Bool → Bool → Bool → Bool → Bool → Bool → Nat
  | true,true,true,true,false,false => 0
  | false,false,false,true,true,true => 1
  | true,false,true,false,false,true => 2
  | true,false,true,true,true,false => 3
  | true,false,false,false,true,true => 4
  | true,true,false,true,true,false => 5
  | false,true,false,false,false,true => 6
  | false,true,true,false,false,true => 7
  | false,false,true,true,true,true => 8
  | true,true,false,false,false,true => 9
  | false,true,true,false,false,false => 10
  | true,false,true,true,false,false => 11
  | true,false,false,true,false,_ => 12
  | _,_,_,_,_,_ => 0

def stamp (x : Row) := digit (x (-1)) (x (-2)) (x (-3)) (x (-4)) (x (-5)) (x 0)

def localBit (x : Row) := read x (stamp x)

variable {s : CTS.Config model.prog} {x y : Row} {t : Nat} {v : Bool}

theorem shows (l : Lower x 0 t) (r : t<12) : stamp x=t := by
  have tab : ∀ i : Fin 12,digit (ground i.val 1) (ground i.val 2) (ground i.val 3)
    (ground i.val 4) (ground i.val 5) (clock i.val)=i.val := by decide +kernel
  have q := tab ⟨_,r⟩
  change stamp x=_
  rw [←l 1,←l 2,←l 3,←l 4,←l 5,←l.current] at q
  exact q

theorem last (l : Lower x 0 11) : stamp (Rule30.step x)=12 := by
  have q : ∀ b : Bool,digit (ground 12 1) (ground 12 2) (ground 12 3)
    (ground 12 4) (ground 12 5) b=12 := by decide +kernel
  have f (i : Nat) (a : 1≤i) (b : i≤5) : Rule30.step x (-↑i)=ground 12 i := by
    have tab : ∀ k : Fin 5,localRule (ground 11 (k.val+2)) (ground 11 (k.val+1))
      (ground 11 k.val)=ground 12 (k.val+1) := by decide +kernel
    have u := tab ⟨i-1,by omega⟩
    change localRule (ground 11 (i-1+2)) (ground 11 (i-1+1)) (ground 11 (i-1))=_ at u
    rw [show i-1+1=i by omega,←l _,←l _,←l _,show 0-↑(i-1+2:Nat)= -↑i-1 by omega,
      show 0-↑(i-1:Nat)= -↑i+1 by omega,Int.zero_sub] at u
    exact u
  have w := q (Rule30.step x 0)
  rw [←f 1 (by decide) (by decide),←f 2 (by decide) (by decide),←f 3 (by decide) (by decide),
    ←f 4 (by decide) (by decide),←f 5 (by decide) (by decide)] at w
  exact w

theorem west (p : sim.Rel s x) (v : Bool) (l : t<12) :
    Lower (run (probe x v) t) 0 t := by
  obtain ⟨_,w⟩ := Blind.stateAt (start p v)
    ((start p v).extend (j:=0) (fun _ r => by omega) (t:=t) (by omega))
  exact w.1

theorem phase (p : sim.Rel s x) (v : Bool) (l : t<13) :
    stamp (run (probe x v) t)=t := by
  by_cases a : t<12
  · exact shows (west p v a) a
  rw [show t=12 by omega]
  exact last (west p v (by decide))

theorem sitePositive (t : Nat) : 0<site t := by unfold site;omega

theorem preserved (l : Lower x 0 t) (v : Bool) :
    Lower (set x t v) 0 t := by
  intro i
  have := sitePositive t
  rw [set,trial,if_neg (by omega),l]

theorem safeEdit (l : Lower x 0 t) (v : Bool) (q : ¬hit x 0) (r : t<11) :
    ¬hit (set x t v) 0 := by
  rintro ⟨a,b⟩
  rw [(preserved l v).current] at a
  have tab : ∀ k : Fin 11,clock k.val=false → site k.val≠1 := by decide +kernel
  have u : site t≠1 := tab ⟨t,r⟩ a
  rw [set,trial,if_neg (by omega)] at b
  exact q ⟨l.current.trans a,b⟩

theorem phaseAfter (p : sim.Rel s x) (v z : Bool) (l : t<12) :
    stamp (Rule30.step (set (run (probe x v) t) t z))=t+1 := by
  have q := west p v l
  by_cases e : t<11
  · have u := (start p v).extend (j:=0) (fun _ r => by omega) (t:=11) (by decide) _ e
    exact shows ((preserved q z).next (safeEdit q z u e)) (by omega)
  obtain rfl : t=11 := by omega
  exact last (preserved q z)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
