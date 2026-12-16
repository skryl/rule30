import Rule30.CompassSirenRetryPhase

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Retry

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch)

/-- A qualifying low at the actual first clearance. The launch and the
tap are certified by the moving queue reader, so this is still a source
for a wire, not an alarm at a fixed site. -/
def Offer (p : Target) (w : Word) (m t : Nat) :=
  let q := Queue.panel (target p).prog
  ∃ s d,
    At p w m s ∧ q.touch (frame (input p w) s) (3*m) ∧
    m%4=0 ∧ q.First (frame (input p w) s) (q.clear (3*m+4)) d ∧
    t=s+q.P*d ∧ run (input p w) t (q.tap (3*m+4)+↑t)=false

theorem honest {p : Target} {w : Word} {m t : Nat} (a : Offer p w m t) :
    Halts next p.marked (initial p.prog w) := by
  obtain ⟨s,d,h,b,c,f,rfl,v⟩ := a
  have e : 3*m/3=m := by omega
  rw [←show 3*m/3=m from e] at c
  obtain ⟨i,_,u⟩ := previous p w m s h
    ⟨3*m,b,c,d,f,by rw [Queue.Panel.after,←Ruler.add];exact v⟩
  exact ⟨i,u⟩

theorem response (q : Queue.Panel) (j : Nat) (u : Word) :
    Response q (q.deck j (flag++u)) j (2^j*11) := by
  have g := raw q j [] (flag++u)
  rw [List.nil_append,show Queue.limit j []=j from rfl] at g
  have e : body (flag++u)=2484+4096*body u := by rw [Queue.append];rfl
  have k : body (flag++u)/16%2≠0 := by omega
  have a : 16*(body (flag++u)/16+1)=(body (flag++u)+1)+11 := by omega
  have b : 2^(j+4)*(body (flag++u)/16+1)-launch j (flag++u)=2^j*11 := by
    rw [Queue.formula,Nat.pow_add,show 2^4=16 from rfl,Nat.mul_assoc,a,
        Nat.mul_add,Nat.add_sub_cancel_left]
  dsimp only at g
  rw [b,decide_eq_false k] at g
  exact g

variable {p : Target} {w : Word}

theorem transmit {m j : Nat} {v : Tape}
    (g : after (start p w) m=packet p j (none::v)) :
    ∃ t≥m, Offer p w m t ∧
      scale p*launch 0 (encode w)+t=scale p*2^(3*m)*(body (render (none::v))+12) := by
  have live : (after (start p w) m).tape≠[] := by rw [g];exact List.cons_ne_nil _ _
  obtain ⟨s,h⟩ := complete (ready p w) live
  obtain ⟨b,a⟩ := sound (ready p w) h
  obtain ⟨e,y⟩ := age (p:=p) (w:=w) h
  rw [g] at e y a
  let q := Queue.panel (target p).prog
  have r := response q (3*m) (render v)
  have t : q.touch (frame (input p w) s) (3*m) := by
    rw [e];exact q.touched _ _
  have k : m%4=0 := by
    have z : (after (start p w) m).phase.val%4=0 := by
      rw [g]
      change (Bell.phase (target p) (4*j)).val%4=0
      rw [scaled];omega
    rw [start,Seal.begin,after] at live z
    obtain ⟨_,_,_,_,u⟩ := Seal.prior live
    rw [u,Nat.zero_add] at z
    have d : 4 ∣ (target p).prog.size := ⟨p.prog.size,rfl⟩
    change m%(target p).prog.size%4=0 at z
    rw [Nat.mod_mod_of_dvd _ d] at z
    exact z
  refine ⟨s+q.P*(2^(3*m)*11),by omega,⟨s,_,h,t,k,?_,rfl,?_⟩,?_⟩
  · rw [e];exact r.1
  · change frame (input p w) (s+q.P*_) _=_
    rw [Ruler.add,e]
    exact r.2
  rw [←Nat.add_assoc,y,Queue.formula,←Nat.mul_assoc,←Nat.mul_assoc]
  change scale p*2^(3*m)*(body (render (none::v))+1)+scale p*2^(3*m)*11=_
  rw [←Nat.mul_add,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.Siren.Retry
