import Rule30.WatchHeadCanalChimeLeadRays

/-! Stationary phase qualification and actual moving displays.
The same 0110 word plays two separate roles. On sites -3..0 it
qualifies the terminal writer among previous launch displays.
On the four moving sites it is the following generated tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Watched.Control.Seven.Edge
open Sound

variable (xs : List Letter) (a : Bool)

def view (t : Nat) (y : Row) := Display.field (fast xs a) (fun i => y (i+↑t))
def seen (i : Nat) := view xs a (visible xs a i) (run (physical xs a) (visible xs a i))

private theorem shown (q : Fast.Clock) (p : q.P=2) (n : Nat) (v : Compass.Pulse.Word)
    (x : Row) (e : q.x=x) (t : Nat) (d : Display.date q n v=t) :
    run x t (q.tap 0+↑t)=decide (v.length≤1) ∧ run x t (q.tap 1+↑t)=v.headD false ∧
      Display.field q (fun i => run x t (i+↑t))=Display.window v := by
  have h := Display.literal q p n v
  rw [d,e] at h
  exact h

theorem screen (i : Nat) :
    let y := run (physical xs a) (visible xs a i)
    let q := fast xs a
    let v := (current xs a i).tape
    y (q.tap 0+↑(visible xs a i))=decide (v.length≤1) ∧
    y (q.tap 1+↑(visible xs a i))=v.headD false ∧
    seen xs a i=Display.window v := by
  exact shown (fast xs a) rfl (steps xs a i) (current xs a i).tape (physical xs a)
    (by simp only [fast]) (visible xs a i) (by unfold visible;rfl)

theorem earlier (i j : Nat) (l : i<j) (h : j≤count xs+1) :
    visible xs a i<visible xs a j := by
  apply Display.separated
  exact Binary.earlier (loaded xs a) (w:=input xs a) rfl
    (fun k p => active xs a k (by omega)) l

theorem beforeWriter (i : Nat) (l : i≤count xs) : visible xs a i≤stage xs := by
  have h : visible xs a i≤visible xs a (count xs) := by
    rcases Nat.lt_or_eq_of_le l with e|rfl
    · exact Nat.le_of_lt (earlier xs a _ _ e (by omega))
    exact Nat.le_refl _
  rw [writerTime] at h
  unfold stage completed
  omega

theorem ordinary (t : Nat) (l : t≤stage xs) :
    face (run (physical xs a) t)=beat t := by
  have h : Quiet (physical xs a) t := fun i u => before _ _ _ (by omega : i≤stage xs)
  exact Sound.normal (h.lower (west _ _))

theorem phaseFive (t : Nat) : beat t=key ↔ t%13=5 := by
  have h : ∀i : Fin 13,beat i.val=key ↔ i.val=5 := by decide +kernel
  have g := h ⟨t%13,by omega⟩
  simp only [beat,ground,Canal.field,Nat.mod_mod] at g
  exact g

theorem phaseWindow (i : Nat) (h : i≤count xs) :
    face (run (physical xs a) (visible xs a i))=key ↔ i=count xs := by
  rw [ordinary _ _ _ (beforeWriter _ _ _ h),phaseFive]
  have g := gate xs
  rcases Nat.lt_or_eq_of_le h with e|e
  · have l := g.2 i e
    rw [visible,Display.date,Display.shift,prefixRank xs a i (by omega)]
    unfold commandTime at l
    omega
  rw [e,writerTime]
  have u := g.1
  unfold elapsed at u
  omega

theorem display (y : Row) :
    view xs true (stage xs+170) y=pins (depth (stage xs)) y := by
  have g (i : Nat) (h : i<6) :
      (fast xs true).tap i+↑(stage xs+170:Nat)=
        site (depth (stage xs))+1+↑(point true i)+170 := by
    rw [Int.natCast_add,←Int.add_assoc,locations,actual _ _ i h]
    rfl
  simp only [view,Display.field,pins,g 2 (by decide),g 3 (by decide),
    g 4 (by decide),g 5 (by decide)]
  rw [show site (depth (stage xs))+1+↑(point true 2)+170=site (depth (stage xs))+201 by rw [point];omega,
    show site (depth (stage xs))+1+↑(point true 3)+170=site (depth (stage xs))+200 by rw [point];omega,
    show site (depth (stage xs))+1+↑(point true 4)+170=site (depth (stage xs))+198 by rw [point];omega,
    show site (depth (stage xs))+1+↑(point true 5)+170=site (depth (stage xs))+195 by simp [point];omega]

theorem exclusive :
    (∀i<count xs+1,seen xs true i≠key) ∧ seen xs true (count xs+1)=key := by
  constructor
  · intro i h
    rw [(screen xs true i).2.2]
    exact (clear xs true i (by omega)).2
  rw [(screen xs true _).2.2,(generated xs).1]
  rfl

theorem stationary (i : Nat) (h : i≤count xs) :
    (face (run (physical xs a) (visible xs a i))=key ∧
      run (physical xs a) (visible xs a i) ((fast xs a).tap 1+↑(visible xs a i))=true) ↔
      Binary.Report (slow xs a) shape 0 i 0 := by
  rw [phaseWindow xs a _ h,(screen xs a i).2.1]
  rcases Nat.lt_or_eq_of_le h with l|rfl
  · exact iff_of_false (fun p => (Nat.ne_of_lt l) p.1) ((launch xs a).1 _ l)
  rw [singleton,(launch xs a).2]
  exact ⟨fun p => p.2,fun h => ⟨rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
