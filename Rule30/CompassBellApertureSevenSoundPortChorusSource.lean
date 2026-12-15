import Rule30.CompassBellApertureSevenSoundPortChorusCode

/-!
The Siren compiler writes 0110 on a marked command. Index 12i+1
inspects the second bit of one packet out of three. A high bit
there is always generated. A mark guarantees arbitrarily late
runs of three flags at this alignment.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass
open Pulse (Word)

variable (p : Plan.Target) (w : Word)

def queue (t : Nat) := (Siren.after (Siren.start p w) t).tape

theorem genuine {t : Nat} (h : queue p w t≠[]) :
    Queue.Flare.Focus.Path.live (Siren.target p).prog (Siren.encode w) (t+1) := by
  intro j l a
  change (Siren.after (Siren.start p w) j).tape=[] at a
  apply h
  unfold queue
  rw [show t=j+(t-j) by omega,Siren.add,Siren.freeze a]
  exact a

theorem prior (i : Nat) (v : Word) (h : queue p w (command i)=true::v) :
    ∃ j, 4*j<12*i ∧ p.marked (Siren.after (CTS.initial p.prog w) j) := by
  rw [←Siren.onset,Siren.test]
  unfold queue command at h
  rw [show 12*i=4*(3*i) by omega,Siren.add,Siren.source] at h
  obtain ⟨j,u,g⟩ := Siren.blocks p 0 (Siren.plain w) (3*i)
  rw [g] at h
  rw [show 12*i=4*(3*i) by omega,Siren.source,g]
  cases u with
  | nil =>
    rw [Siren.freeze (by rfl)] at h
    contradiction
  | cons a u =>
    cases a with
    | some b =>
      rw [Siren.opening] at h
      simp [Seal.state] at h
    | none =>
      exact Siren.beacon [] (Siren.render u)

private theorem aligned {t n : Nat} (f : Siren.AtFront p w t (n+1)) : t%4=0 := by
  obtain ⟨j,v,g⟩ := f
  rw [Siren.more,List.cons_append] at g
  have h : (Siren.after (Siren.start p w) t).tape≠[] := by
    rw [g]
    exact List.cons_ne_nil _ _
  have b : (Siren.after (Siren.start p w) t).phase.val%4=0 := by
    rw [g]
    change (Bell.phase (Siren.target p) (4*j)).val%4=0
    rw [Siren.scaled]
    omega
  rw [Siren.start,Seal.begin,Siren.after] at h b
  obtain ⟨_,_,_,_,e⟩ := Seal.prior h
  rw [e,Nat.zero_add] at b
  have d : 4 ∣ (Siren.target p).prog.size := ⟨p.prog.size,rfl⟩
  change t%(Siren.target p).prog.size%4=0 at b
  rwa [Nat.mod_mod_of_dvd _ d] at b

private theorem shifted {t n : Nat} (k : Nat) (g : Siren.AtFront p w t (n+k)) :
    Siren.AtFront p w (t+4*k) n := by
  induction k generalizing t with
  | zero => exact g
  | succ k ih =>
    obtain ⟨j,v,e⟩ := g
    rw [show t+4*(k+1)=t+4+4*k by omega]
    apply ih
    refine ⟨j+1,v++Siren.write p j none,?_⟩
    rw [Siren.add,e,←Nat.add_assoc,Siren.more,List.cons_append,Siren.cycle,List.append_assoc]

theorem recurring (h : Halts CTS.next p.marked (CTS.initial p.prog w)) (b : Nat) :
    ∃ i≥b, ∃ v : Word, queue p w (command i)=target++v := by
  obtain ⟨t,l,g⟩ := Siren.growth p w h (3*b+3)
  have z : 2^3≤2^(3*b+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have d : t%4=0 := aligned p w (n:=2^(3*b+3)-1) (by rwa [Nat.sub_add_cancel (by omega)])
  let i := (t+11)/12
  let k := (12*i-t)/4
  have a : k≤2 ∧ t+4*k=12*i ∧ b≤i := by unfold k i;omega
  let n := 2^(3*b+3)-k-3
  have f := shifted p w (n:=n+3) (t:=t) k (by rw [show n+3+k=2^(3*b+3) by unfold n;omega];exact g)
  obtain ⟨j,v,e⟩ := f
  rw [a.2.1,Siren.more,Siren.more,Siren.more,List.cons_append,List.cons_append,List.cons_append] at e
  refine ⟨i,a.2.2,Siren.render (Siren.train n++v),?_⟩
  rw [queue,command,Siren.add,e,Siren.pulse]
  rfl

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
