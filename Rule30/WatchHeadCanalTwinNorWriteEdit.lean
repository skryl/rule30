import Rule30.WatchHeadCanalTwinNorWriteProgram

/-! A causal test can replace either or both generated cells between
two blocks. All earlier ticks are still monitored for false alarms. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
open Rule30.CyclicScan
open Twin (Bits)
open ForwardLoom.Braid (view edit)
open ForwardLoom.Braid.Trio (stored)
set_option Elab.async false

def splice (x : Row) (t : Nat) (a : Row) (i : Nat) :=
  if i<t then run x i else run a (i-t)

def replay (x : Row) (d : Int) (j : Nat) (w : Bits) :=
  splice x (duration j) (replace (run x (duration j)) (site d j) w)

variable {x a : Row} {d : Int} {p q : Program} {z : Bits} {t j n : Nat}

theorem Loaded.change (h : Loaded x d p z) (w : Bits) :
    Loaded (replace x d w) d p w := by
  have m : view (replace x d w) d=edit (edit (view x d) 10 w.1) 6 w.2 := by
    funext i
    simp [replace,view,edit]
  rw [Loaded,m]
  exact (Twin.Station.high h w.1).low w.2

theorem later (x a : Row) (j i : Nat) : splice x j a (j+i)=run a i := by
  rw [splice,if_neg (by omega),Nat.add_sub_cancel_left]

theorem join (u : Lower (run x (j+t)) (source (j+t) n) 11)
    (v : Ready (run a t) (source (j+t) n) z) :
    Finished (splice x j a) (j+t) n z := by
  refine ⟨?_,by rw [later];exact v,?_⟩
  · intro i l
    by_cases b : i<j
    · rw [splice,if_pos b];exact priorSafe u (by omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    rw [later]
    have h := rewind v.1 (i:=q) (by omega)
    let c := j+q+13*n+12
    rw [show source (j+t) n-41*↑(t-q:Nat)=41*↑(c+1:Nat) by
      unfold source links c;omega] at h
    have r := TwinGate.Line.reach h (c+1)
    have f := h.far c
    rw [Int.sub_self] at r f
    exact ⟨r.phase (by unfold c;omega),f⟩
  intro i
  rw [Nat.add_assoc,later,later,run_add]

theorem restart (p q : Program) (z w : Bits) (e : Row) (n : Nat) :
    let k := (p++q).length
    let d := start k n
    let x := install (p++q) z e n
    let y := replay x d p.length w
    Loaded (y (duration p.length)) (site d p.length) q w ∧
    Tag.Executes y (duration k) n (eval q w) := by
  have h := ((mounted (p++q) z e n).follow (p:=p) (q:=q)).change w
  have e₁ : site (start (p++q).length n) p.length=
      source (duration (p++q).length) n+23+99*↑q.length := by
    rw [site,start,List.length_append];omega
  have e₂ : duration (p++q).length=duration p.length+duration q.length := by
    rw [List.length_append];unfold duration;omega
  constructor
  · simp only [replay,splice,if_neg (Nat.lt_irrefl _),Nat.sub_self,run]
    exact h
  have g := (endPanel (p++q) z e n).1
  rw [e₁] at h
  have b := h.finish
  rw [←e₁] at b
  rw [e₂] at b g
  rw [e₂]
  exact Tag.execute (join g b)

theorem inputs (p : Program) (z w : Bits) (e : Row) (n : Nat) (j : Int)
    (a : j≠start p.length n+10) (b : j≠start p.length n+6) :
    install p z e n j=install p w e n j := by
  simp only [install,view,Twin.attach]
  split
  · rfl
  split
  · have h : ∀u v i l : Bool,∀s : Fin 11,s.val≠10 → s.val≠6 →
        (stored u v true).testBit s.val=(stored i l true).testBit s.val := by decide +kernel
    have c : (-start p.length n+j).toNat ≠ 10 := by omega
    have d : (-start p.length n+j).toNat ≠ 6 := by omega
    exact h z.1 z.2 w.1 w.2 ⟨(-start p.length n+j).toNat,by omega⟩ c d
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
