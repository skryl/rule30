import Rule30.CompassConstant
import Rule30.CompassLabel

/-!
A source configuration is the program index together with the
entire growing word. A one at a labelled instruction is the
halting condition. Every cyclic program has fixed exteriors.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Watched (pack pack_bit)

def next (p : Program) (z : Nat × Nat) := (z.1+1,(p z.1).next z.2)
def done (p q : Program) (k : Nat) (z : Nat × Nat) :=
  (p z.1).value z.2=true ∧ Matches p (z.1+1) q 0 k

theorem running {p : Program} {i : Nat} {x : Row} (h : Ready 1 (tape p i) x) :
    Active (p i) (contact false (tape p (i+1))) x := by
  rw [fixed] at h
  exact h

def simulation (p q : Program) (k : Nat) : Simulation (next p) (done p q k) (label q k) where
  Rel z x := Ready 1 (tape p z.1) x ∧ Packed x 0 z.2
  finish := by
    rintro ⟨i,s⟩ x ⟨h,r⟩ ⟨b,e⟩
    have a := running h
    exact ⟨953,a.track.mpr ⟨(a.saved r).trans b,(match_forever _ _ _ _ _).mpr e⟩⟩
  advance := by
    rintro ⟨i,s⟩ x ⟨h,r⟩ notDone
    dsimp only [next,done] at h r notDone ⊢
    have a := running h
    have f := a.next r
    refine ⟨2634,by decide,⟨a.reset,f⟩,?_⟩
    intro t lt hit
    have mark := (fires.mp (track_in hit)).1
    have e := (timing a.mark (running a.reset).band lt).mp mark
    subst t
    obtain ⟨b,v⟩ := a.track.mp hit
    exact notDone ⟨(a.saved r).symm.trans b,(match_forever _ _ _ _ _).mp v⟩

theorem halts (p q : Program) (k w : Nat) :
    Halts (next p) (done p q k) (0,startWord w) ↔
      (label q k).eventually (start (tape p 0) w) :=
  (simulation p q k).correct (show (simulation p q k).Rel _ _ from
    And.intro (start_ready _ _) (start_pack _ _))

def encoding (p : Program) (a d : Nat) (hd : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => tape p 0 (a+i.val)),by rw [List.length_ofFn];exact hd⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+202+w.length) => start (tape p 0) (pack w) (-↑a+i.val)

private theorem wrap {p : Program} {a d : Nat} (hd : 0<d)
    (e : ∀ i≥a, tape p 0 (i+d)=tape p 0 i) (n : Nat) :
    tape p 0 (a+n)=tape p 0 (a+n%d) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<d
    · rw [Nat.mod_eq_of_lt small]
    let j := n-d
    have h : j+d=n := Nat.sub_add_cancel (by omega)
    have u := Nat.add_mod_right j d
    rw [h] at u
    rw [show a+n=a+j+d by omega,e _ (by omega),ih j (by omega),u]

theorem encoded (p : Program) (a d : Nat) (hd : 0<d)
    (e : ∀ i≥a, tape p 0 (i+d)=tape p 0 i) (w : List Bool) :
    (encoding p a d hd).row w=start (tape p 0) (pack w) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hd e,start,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [start,if_neg (by omega),input,seed,if_neg (by omega),
    pack_bit,List.getElem?_eq_none (by omega)]
  simp [Period.read]

theorem Cyclic.has_encoding {p : Program} {i r : Nat} (h : Cyclic p i r) (pos : 0<r) :
    ∃ enc : Encoding, ∀ w,
      enc.row w=start (tape p 0) (pack w) ∧
      ∀ (q : Program) (k : Nat), Halts (next p) (done p q k) (0,startWord (pack w)) ↔
        (label q k).eventually (enc.row w) := by
  obtain ⟨a,d,hd,e⟩ := h.exterior pos
  let b := (-a).toNat
  have rep (j : Nat) (hi : b≤j) : tape p 0 (j+d)=tape p 0 j := by
    have u := (e 0).1 (-1-j) (by unfold b at hi;omega)
    rw [start,start,if_pos (by omega),if_pos (by omega),
       show ((-1:Int)-(-1-j-d)).toNat=j+d by omega,
       show ((-1:Int)-(-1-j)).toNat=j by omega] at u
    exact u
  refine ⟨encoding p b d hd,fun w => ⟨encoded p b d hd rep w,fun q k => ?_⟩⟩
  rw [encoded p b d hd rep,halts]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
