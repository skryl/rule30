import Rule30.GridRevisitClockRailEightRestart

/-!
First occurrence at a stationary detector. The word itself gives
the answer to a threshold test. The first match also encodes the
full count if we record its time and decode it externally.
-/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open Cap (Layout Line close)
open Machine (Safe value Cmd)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12500

variable {k i s n d p r t j l c z : Nat} {y : Row} {b : Bool} {u : List Cmd}

theorem quiet (a : Layout s n d p r k c) (g : Line y s n d p i false)
    (e : c=i+218*j+44) (l : t+1537≤r-1913-10695*j) :
    ¬hit (close y p r) (-6) t := by
  have z := a.edge
  have q := a.due
  have b := a.stock
  let m := k-15*j-3
  have time : r-1913-10695*j=d+date i false m := by
    simp only [date,speed,Bool.false_eq_true,if_false,m];omega
  have h : s+d+date i false m+7=n+713*m := by
    simp only [date,speed,Bool.false_eq_true,if_false,m];omega
  apply noEarly (p:=p) (r:=r)
  exact fun _ _ => Pair.early a g h (by omega) (by omega)

def First (x : Row) (t : Nat) := hit x (-6) t ∧ ∀u<t,¬hit x (-6) u

theorem earliest (h : hit y (-6) t) : ∃u≤t,First y u := by
  let pulse := fun v : Nat => decide (∀q : Fin 8,Rule30.run y (v+q.val) (-6)=word q.val)
  have z (v : Nat) : pulse v=true ↔ hit y (-6) v := by
    unfold pulse
    rw [decide_eq_true_eq]
    exact ⟨fun e q b => e ⟨q,b⟩,fun e q => e q.val q.isLt⟩
  obtain ⟨l,q,w⟩ := Odometer.first_spec pulse t
  refine ⟨_,l,(z _).mp ?_,fun j b e => Bool.false_ne_true ((q j b).symm.trans ((z _).mpr e))⟩
  cases e : pulse (Odometer.first pulse t) with
  | true => rfl
  | false => rw [w e] at e; exact e.symm.trans ((z t).mpr h)

theorem window (a : Layout s n d p r k c) (g : Line y s n d p i false)
    (e : c=i+218*j+44) :
    ∃t,First (close y p r) t ∧ t≤r-1913-10695*j ∧ r-1913-10695*j<t+1537 := by
  obtain ⟨t,l,v⟩ := earliest (pass a g e)
  exact ⟨_,v,l,Nat.lt_of_not_le (fun w => quiet a g e w v.1)⟩

open Pair (board limit read counter)

theorem time (h : Safe 0 u) (l : value 0 u≤z) :
    ∃t,First (board 218 (218*z+44) u false) t ∧
      t≤limit u.length z-10695*(z-value 0 u) ∧
      limit u.length z-10695*(z-value 0 u)<t+1537 := by
  obtain ⟨t,g,a,q⟩ := window (Pair.layout (218*u.length) (218*z+44))
    (Pair.delivers h 218 (218*z+44) false) (j:=z-value 0 u) (by omega)
  exact ⟨t,by rw [board,Pair.base,Pair.size];exact g,a,q⟩

theorem output (h : Safe 0 u)
    (f : First (board 218 (218*z+44) u b) t) :
    b=false ∧ read u.length z t=value 0 u := by
  obtain ⟨e,l⟩ := (test h z b).mp ⟨t,f.1⟩
  subst b
  obtain ⟨r,g,w,v⟩ := time h l
  have eq : t=r := by
    by_cases m : t<r
    · exact False.elim (g.2 t m f.1)
    by_cases k : r<t
    · exact False.elim (f.2 r k g.1)
    omega
  refine ⟨rfl,?_⟩
  have pos : 0<t := by
    apply Nat.lt_of_not_le
    intro e
    have := Pair.layout (218*u.length) (218*z+44)
    have a := this.due
    have c := this.stock
    unfold limit at *
    omega
  unfold Pair.read
  omega

theorem result (h : Safe 0 u) :
    (∃t,First (counter u) t) ∧ ∀t,First (counter u) t → read u.length u.length t=value 0 u := by
  have l := Pair.bound 0 u
  obtain ⟨t,g,_⟩ := time (z:=u.length) h (by omega)
  exact ⟨⟨t,g⟩,fun _ w => (output h (z:=u.length) (b:=false) w).2⟩

end Rule30.Grid.Revisit.ClockRail.Eight
