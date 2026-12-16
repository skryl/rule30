import Rule30.PentaLeverCollapse
import Rule30.PentaSlantVisits

/-! The active branch observes the same first departures as Slant.
The idle branch never departs. Both display the same input and
generated slots before the first active visit to each slot. -/
namespace Rule30.Penta.Slant.Lever
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance HiddenTile.Pace
open HiddenTile.Balance.Lever (panel)
set_option Elab.async false

theorem piecesAt (k : Nat) (u v : Word) :
    pieces k (u++v)=payload u++(payload v++rest k) := by
  rw [pieces,line,part,payload_append,List.append_assoc,List.append_assoc];rfl

theorem coldAt (a : Bool) (k : Nat) (u : Word) (b : Bool) (v : Word)
    (t : Nat) (l : t<crossing u+48) :
    Cold (Ruler.frame (Balance.Lever.source a k (u++b::v)) t) (laneAt k u v+8226) ((t+3)%17)
      (steel b++(payload v++rest k)) := by
  have h := piecesAt k u (b::v)
  rw [show payload (b::v)=payload [b]++payload v from payload_append [b] v,List.append_assoc] at h
  rw [split,show payload u++((Piece.short::steel b)++(payload v++rest k))=
      (payload u++[Piece.short])++(steel b++(payload v++rest k)) by
      simp [List.append_assoc]] at h
  obtain ⟨j,p,r,e,z,_,f⟩ := Balance.Lever.protectedSlice a h (t:=t) (by
    rw [ticks_append,←Nat.add_assoc,duration_of,show ticks [Piece.short]=48 by rfl]
    exact l)
  rw [width_append,(spanOf u).1,show Pace.width [Piece.short]=54 by rfl,
    List.length_append,List.length_cons] at z
  rw [offset_append,show Pace.offset [Piece.short]=3 by rfl] at f
  have g := (spanOf u).2
  rw [show laneAt k u v+8226=j-↑(Pace.width r) by
    unfold laneAt position
    rw [show u.length+1+v.length=u.length+(v.length+1) by omega];omega]
  exact e.endOf.phase_eq (by omega)

theorem sample (a : Bool) (k : Nat) (u : Word) (b : Bool) (v : Word)
    (t : Nat) (l : t<crossing u+48) :
    Strip (run (panel a k (u++b::v)) t) (site k u v t) 8226 (plate b t) := by
  have h := strip (coldAt a k u b v t l)
  rw [(measure b).1,show laneAt k u v+8226-↑(8226:Nat)=laneAt k u v by omega] at h
  intro i hi
  rw [site,show laneAt k u v+↑t+↑i=laneAt k u v+↑i+↑t by omega,←Ruler.frame,
    Balance.Lever.east _ _ _ _ _ (by
      unfold laneAt position launch
      rw [List.length_append,List.length_cons,
        show u.length+1+v.length=u.length+(v.length+1) by omega]
      omega)]
  exact h i hi

theorem low {z : Row} {j : Int} {k : Nat} {u v : Word} {p : Nat}
    (h : Cold z j p (payload u++(payload v++rest k))) :
    Cold z j p (payload u) := cold (strip h)

theorem clocked (a : Bool) (k : Nat) (u v : Word) (t : Nat)
    (d : a=true ∨ t≤release u) :
    Ruler.frame (panel a k (u++v)) t (position k (u++v).length u.length)=
      if a=false ∧ t=release u then false else lane false t 0 := by
  have f := piecesAt k u v
  have o := (spanOf u).2
  rw [Balance.Lever.east _ _ _ _ _ (by unfold position launch;rw [List.length_append];omega),
    position,show 8280*(↑u.length:Int)=↑(Pace.width (payload u)) by rw [(spanOf _).1];omega]
  have m : lane false (t+Pace.offset (payload u)) 0=lane false t 0 := by
    rw [lane,lane,clock,clock,show (t+Pace.offset (payload u))%17=t%17 by omega]
  cases a
  case true =>
    rw [if_neg (by simp),←m]
    have c := Balance.Lever.resting k (u++v) t
    rw [f] at c
    apply (low c).bottom
    intro i hi
    rw [Balance.Lever.laneAll _ _ _ _ (by omega),lane,show
      ((launch k (u++v).length+↑i-launch k (u++v).length)%26).toNat=i by omega]
    change _=Nat.testBit (clock false t%2^2) i
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  have bound : t≤68+ticks (payload u)+9 := by rw [duration_of];unfold release at d;simp_all
  by_cases b : t<68
  · rw [if_neg (by unfold release crossing;omega),←m]
    obtain ⟨c,g⟩ := Balance.Lever.approach k (u++v) t (by omega)
    rw [f] at c
    exact (low c).bottom (g.trim (by omega) (Balance.Lever.phaseCheck ⟨t,b⟩))
  have q := Balance.Lever.pulse k (u++v)
  rw [f] at q
  have hot : Hot (Ruler.frame (Balance.Lever.source false k (u++v)) 68)
      (launch k (u++v).length) (payload u) := ⟨low q.1,q.2⟩
  have g := hot.read (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at g
  rw [g,lane,lane,clock,clock,release,←duration_of,
    show (t-68+Pace.offset (payload u))%17=t%17 by omega]
  simp only [true_and]
  split <;> split <;> first | rfl | omega

theorem trigger (a : Bool) (k : Nat) (u v : Word) (t : Nat) :
    broken (panel a k (u++v)) (position k (u++v).length u.length) t ↔
      a=false ∧ t=release u := by
  have f (s : Nat) (h : a=true ∨ s≤release u) :
      run (panel a k (u++v)) s (position k (u++v).length u.length+↑s)≠lane false s 0 ↔
        a=false ∧ s=release u := by
    rw [←Ruler.frame,clocked a k u v s h]
    split
    · rename_i e
      rw [lane,clock,show s%17=9 by unfold release crossing at e;omega]
      exact iff_of_true (by decide) e
    simp_all
  constructor
  · rintro ⟨y,p⟩
    by_cases e : a=true ∨ t≤release u
    · exact (f t e).mp y
    have b : a=false := by simp at e;exact e.1
    exact False.elim (((f _ (Or.inr (Nat.le_refl _))).mpr ⟨b,rfl⟩)
      (p _ (Nat.lt_of_not_ge fun l => e (Or.inr l))))
  rintro ⟨z,rfl⟩
  refine ⟨(f _ (Or.inr (Nat.le_refl _))).mpr ⟨z,rfl⟩,?_⟩
  intro s e
  exact Classical.byContradiction fun g =>
    (Nat.ne_of_lt e) ((f s (Or.inr (Nat.le_of_lt e))).mp g).2

end Rule30.Penta.Slant.Lever
