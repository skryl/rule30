import Rule30.TrackSpoolDuoStart

/-! The complete observation window only requires the installed
patch and its eastern periodic tail. A western extension can
supply an independent device on the same ordinary orbit. -/
namespace Rule30.TrackSpool.Duo
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def Installed (x : Row) (z : Int) (v : List (Sym α)) :=
  ∀i,z-↑(extent a c v.length)<i → x i=board a c z v i

def observed (x : Row) (z : Int) (n i : Nat) :=
  observe a c (run x (time a c n i)) z n i

theorem installed (z : Int) (v : List (Sym α)) : Installed a c (board a c z v) z v :=
  fun _ _ => rfl

namespace Installed

variable {a c} {x : Row} {z : Int} {v : List (Sym α)} {w : List α} {t : Sym α}
  {i : Nat}

theorem front (d : Installed a c x z v) : Front.East x z := by
  intro i l
  rw [d i (by omega),east a c z v _ l]

theorem layout (d : Installed a c x z v) :
    Cross.view x 0 z (words a c v).length=words a c v := by
  apply Cross.see
  intro j l
  have k := l
  rw [measure] at k
  rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,d _ (by omega),board,if_pos (by omega),
    show (z-(z-↑j)).toNat=j by omega,List.getElem?_eq_getElem l];rfl

theorem active (d : Installed a c x z v) (i : Nat) :
    ReadyAt a c x (base a c v.length i) z v := by
  let e := extent a c v.length+i
  have hh : Cross.border x (Quad.date e) z 6=Quad.east :=
    congrArg (List.take 6) (Cross.lead x z d.front e)
  have g : Cross.view x (Quad.date e+6) z (words a c v).length=words a c v := by
    rw [Quad.date,show Cross.time e+6+6=Cross.time e+12 by omega,
      Cross.recalled d.front (by rw [measure];unfold e;omega)]
    exact d.layout
  rw [words,List.length_append,Cross.collect] at g
  obtain ⟨f,b⟩ := List.append_inj g (Cross.length _ _ _ _)
  have p := Cross.block x (Quad.date e) z 6 (Quad.lead false).length
  rw [hh,f] at p
  have h := (congrArg Prod.fst p).symm.trans (Quad.start false).2
  rw [(Quad.start _).1] at b h
  exact ⟨h,b⟩

theorem same (d : Installed a c x z (t::v)) (g : Packed true w (t::v))
    (j : t≠.junk) (e : Ready c w) (i : Nat) :
    observed a c x z (t::v).length i=shown a c z (t::v) i := by
  have b := d.active i
  have f := Duo.active a c z (t::v) i
  by_cases l : i=0
  · simp only [observed,shown,time,observe,l,show ¬(0:Nat)=1 by decide,↓reduceIte,Nat.add_zero] at *
    exact (input b).trans (input f).symm
  by_cases k : i=1
  · simp only [observed,shown,time,observe,l,k,show ¬(1:Nat)=0 by decide,↓reduceIte] at *
    exact (firstImage b g j).trans (firstImage f g j).symm
  simp only [observed,shown,time,observe,l,k,↓reduceIte,Nat.add_zero]
  exact (secondImage b g j e).trans (secondImage f g j e).symm

theorem start (d : Installed a c x z (frame w)) (e : Ready c w) (i : Nat) :
    observed a c x z (frame w).length i=shown a c z (frame w) i := by
  obtain ⟨t,v,rfl⟩ := List.exists_cons_of_ne_nil e.1
  exact same d (Track.initial e.1) (by simp) e i

end Installed
end Rule30.TrackSpool.Duo
