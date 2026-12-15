import Rule30.ForwardRhythmSurvey

/-!
The extra zero and the last read bring the total correction to
the value needed for a shift of 128 rear units. The final side
and current position become the initial write marker.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk level scale AtLevel)
open ForwardEdge (At Port)
open ForwardLocal (now rate)

variable {p : Program} {O n : Nat} {w : Word} {a : Desk} {i : Int}

theorem End.marker (g : End p O false n a i) (x : Int) :
    let d := (data p).length
    ∃ z y, Load d a i x z (size d (unit n)) y ∧ At p O z (3*n+2) (92*unit n) ∧
      y=x+4*((now d z.pose:Int)-now d a)-448*budget d (unit n) := by
  obtain ⟨e,r,h,u,v,l,c⟩ := g.stop
  have k : last false n+(e.long+e.short)=92*unit n := by
    rw [last,base,if_neg (by decide),u,v,eight];omega
  have b : AtLevel (last false n+(e.long+e.short)) (3*n+2) := by
    refine ⟨11,?_⟩
    rw [k,unit,Nat.pow_add,show 2^2=4 from rfl];omega
  have m : At p O (e.save (data p).length) (3*n+2) (92*unit n) := by
    rw [←k]
    exact freeze l _ b
  have q := Load.done r h ((r.fare x _).mpr rfl)
  rw [c,size_width] at q
  refine ⟨_,_,q,m,?_⟩
  rw [u,eight,rate _ 8,rate _ 8,Hit.save]
  dsimp only
  omega

theorem Active.scan (f : Active p O false n w a i) (x : Int) :
    let d := (data p).length
    ∃ z y, Load d a i x z (size d (scale n w)) y ∧ At p O z (level n w+2) (92*scale n w) ∧
      y+size d (scale n w)=x+4*((now d z.pose:Int)-now d a)+8*budget d (unit n) := by
  induction w generalizing n a i x with
  | nil =>
    obtain ⟨e,r,h,u,_,g⟩ := f.drain
    obtain ⟨z,y,s,m,l⟩ := g.marker
      (x+4*((now (data p).length (e.out (data p).length):Int)-now (data p).length a)
        -7*budget (data p).length e.long)
    dsimp only
    rw [empty_scale,show level n []=3*n by simp [level,Queue.limit]]
    refine ⟨_,_,.next r h ((r.fare x _).mpr rfl) s,m,?_⟩
    rw [u,rate _ 8] at l
    rw [size]
    omega
  | cons b w ih =>
    obtain ⟨e,r,h,u,_,g⟩ := f.pop
    obtain ⟨z,y,s,m,l⟩ := ih g
      (x+4*((now (data p).length (e.out (data p).length):Int)-now (data p).length a)
        -7*budget (data p).length e.long)
    dsimp only
    rw [scale,ForwardBounce.level_pop]
    refine ⟨_,_,.next r h ((r.fare x _).mpr rfl) s,m,?_⟩
    rw [u,eight,rate _ 8] at l
    rw [scale] at l
    omega

end Rule30.ForwardRhythm
