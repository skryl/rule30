import Rule30.PentaTwistPin

/-! A sender supplies the ordinary records on both branches. As in
Lever the first missed seam clock comes only on the active branch. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance (launch position crossing pieces rest spanOf strip payload_append duration_of)
open HiddenTile.Balance.Socket (panel Sends)
open HiddenTile.Pace (Cold Hot ticks)
open HiddenTile.Pace (width_append offset_append)
open Lever (piecesAt low)
set_option Elab.async false

variable {z : Row} {a : Bool}
theorem coldAt (h0 : Sends z a) (k : Nat) (u : Word) (b : Bool) (v : Word)
    (t : Nat) (l : t<crossing u+48) :
    Cold (Ruler.frame (Balance.Socket.full z k (u++b::v)) t) (laneAt k u v+8226) ((t+3)%17)
      (steel b++(Balance.payload v++rest k)) := by
  have h := piecesAt k u (b::v)
  rw [show Balance.payload (b::v)=Balance.payload [b]++Balance.payload v from payload_append [b] v,List.append_assoc] at h
  rw [Slant.split,show Balance.payload u++((Pace.Piece.short::steel b)++(Balance.payload v++rest k))=
      (Balance.payload u++[Pace.Piece.short])++(steel b++(Balance.payload v++rest k)) by
      simp [List.append_assoc]] at h
  obtain ⟨j,p,r,e,z,_,f⟩ := h0.protect h (t:=t) (by
    rw [Pace.ticks_append,←Nat.add_assoc,duration_of,show ticks [Pace.Piece.short]=48 by rfl]
    exact l)
  rw [width_append,(spanOf u).1,show Pace.width [Pace.Piece.short]=54 by rfl,
    List.length_append,List.length_cons] at z
  rw [offset_append,show Pace.offset [Pace.Piece.short]=3 by rfl] at f
  have g := (spanOf u).2
  rw [show laneAt k u v+8226=j-↑(Pace.width r) by
    unfold laneAt position
    rw [show u.length+1+v.length=u.length+(v.length+1) by omega];omega]
  exact e.endOf.phase_eq (by omega)

theorem sampled (h0 : Sends z a) (k : Nat) (u : Word) (b : Bool) (v : Word)
    (t : Nat) (l : t<crossing u+48) :
    Strip (run (panel z k (u++b::v)) t) (site k u v t) 8226 (plate b t) := by
  have h := Balance.strip (coldAt h0 k u b v t l)
  rw [(measure b).1,show laneAt k u v+8226-↑(8226:Nat)=laneAt k u v by omega] at h
  intro i hi
  rw [site,show laneAt k u v+↑t+↑i=laneAt k u v+↑i+↑t by omega,←Ruler.frame,
    Balance.Socket.east _ _ _ _ _ (by
      unfold laneAt position launch
      rw [List.length_append,List.length_cons,
        show u.length+1+v.length=u.length+(v.length+1) by omega]
      omega)]
  exact h i hi

theorem clockRule (h0 : Sends z a) (k : Nat) (u v : Word) (t : Nat)
    (d : a=false ∨ t≤release u) :
    Ruler.frame (panel z k (u++v)) t (position k (u++v).length u.length)=
      if a=true ∧ t=release u then false else lane false t 0 := by
  have f := piecesAt k u v
  have o := (spanOf u).2
  rw [Balance.Socket.east _ _ _ _ _ (by unfold position launch;rw [List.length_append];omega),
    position,show 8280*(↑u.length:Int)=↑(Pace.width (Balance.payload u)) by rw [(spanOf _).1];omega]
  have m : lane false (t+Pace.offset (Balance.payload u)) 0=lane false t 0 := by
    rw [lane,lane,clock,clock,show (t+Pace.offset (Balance.payload u))%17=t%17 by omega]
  by_cases b : t<68 ∨ a=false
  · have c := h0.cold k (u++v) (t:=t) (b.imp (fun _ => by omega) id)
    rw [f] at c
    rw [if_neg (by rcases b with e|e;unfold release crossing;omega;simp [e]),←m]
    exact (low c).bottom (h0.pair k _ b)
  have e : a=true := by simp at b;exact b.2
  have bound : t≤68+ticks (Balance.payload u)+9 := by
    rw [duration_of];unfold release at d;simp_all
  have q := h0.pulse k (u++v) e
  rw [f] at q
  have hot : Hot (Ruler.frame (Balance.Socket.full z k (u++v)) 68)
      (launch k (u++v).length) (Balance.payload u) := ⟨low q.1,q.2⟩
  have g := hot.read (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at g
  rw [g,lane,lane,clock,clock,release,←duration_of,e,
    show (t-68+Pace.offset (Balance.payload u))%17=t%17 by omega]
  simp only [true_and]
  split <;> split <;> first | rfl | omega

theorem trigger (h0 : Sends z a) (k : Nat) (u v : Word) (t : Nat) :
    broken (panel z k (u++v)) (position k (u++v).length u.length) t ↔
      a=true ∧ t=release u := by
  have f (s : Nat) (h : a=false ∨ s≤release u) :
      run (panel z k (u++v)) s (position k (u++v).length u.length+↑s)≠lane false s 0 ↔
        a=true ∧ s=release u := by
    rw [←Ruler.frame,clockRule h0 k u v s h]
    split
    · rename_i e
      rw [lane,clock,show s%17=9 by unfold release crossing at e;omega]
      exact iff_of_true (by decide) e
    simp_all
  constructor
  · rintro ⟨y,p⟩
    by_cases e : a=false ∨ t≤release u
    · exact (f t e).mp y
    have b : a=true := by simp at e;exact e.1
    exact False.elim (((f _ (Or.inr (Nat.le_refl _))).mpr ⟨b,rfl⟩)
      (p _ (Nat.lt_of_not_ge fun l => e (Or.inr l))))
  rintro ⟨z,rfl⟩
  refine ⟨(f _ (Or.inr (Nat.le_refl _))).mpr ⟨z,rfl⟩,?_⟩
  intro s e
  exact Classical.byContradiction fun g =>
    (Nat.ne_of_lt e) ((f s (Or.inr (Nat.le_of_lt e))).mp g).2

end Rule30.Penta.Slant.Twist
