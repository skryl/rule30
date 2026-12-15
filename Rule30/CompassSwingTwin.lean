import Rule30.CompassSwingToken

/-!
Only the last two strict-record outcomes enter the pair
criterion. The pairs recur arbitrarily late exactly on marked
inputs. Each reporting cell is read at a first strict return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (blank clear)
open ForwardSlice (device)
open Plan (Target)
open Pulse (Word)
open Siren (after input target)
open CTS (initial next)

variable {p : Target} {w : Word} {m t : Nat} {r : Int}

theorem pair (p : Target) (w : Word) (m : Nat) :
    (∃ t r, Twin p w m t r) ↔ ∃ v, (after (Siren.start p w) m).tape=true::true::v := by
  rw [←adjacent (p:=p) (finalBit p w m)]
  constructor
  · rintro ⟨t,r,g⟩
    obtain ⟨_,_,_,_,k,a,b,c,_⟩ := (twin ..).mp g
    have q := (sound k).2
    exact ⟨q.token.mp ⟨_,a⟩,(q.advance b).1.token.mp ⟨_,c⟩⟩
  rintro ⟨u,v⟩
  have e : (after (Siren.start p w) m).tape≠[] := by
    intro z
    rw [z] at u;contradiction
  obtain ⟨y,g⟩ := complete e
  obtain ⟨s,k⟩ := (sound g).2.token.mpr u
  obtain ⟨f,z,b,a,_⟩ := (sound g).2.command e
  obtain ⟨t,c⟩ := a.token.mpr v
  exact ⟨_,_,(twin ..).mpr ⟨y,z,f,s,g,k,b,c,rfl⟩⟩

theorem Twin.physical (g : Twin p w m t r) :
    (∃ s>m, s<t ∧ (t-s)%7=1 ∧ blank (film p w t) r=true ∧
      ∀ u, s<u → u<t → blank (film p w u) r=false) ∧
    run (input p w) (Queue.budget (width p) t) (r+↑(Queue.budget (width p) t))=false := by
  obtain ⟨y,z,f,s,k,a,b,c,rfl⟩ := (twin ..).mp g
  obtain ⟨d,h⟩ := sound (Prefix.more k b)
  exact ⟨⟨z.point.time,by omega,c.contact⟩,
    (clear ..).mp c.contact.2.2.1 _ (Int.le_refl _) h.edge⟩

theorem Twin.prior (g : Twin p w m t r) :
    ∃ i, 4*i<m ∧ p.marked (after (initial p.prog w) i) := by
  obtain ⟨v,e⟩ := (pair ..).mp ⟨t,r,g⟩
  rw [←Siren.onset,Siren.test,e]
  exact ⟨[],v,rfl⟩

theorem pairs (p : Target) (w : Word) (h : Halts next p.marked (initial p.prog w))
    (n : Nat) : ∃ m≥4*n+1, ∃ t>m, ∃ r, Twin p w m t r := by
  obtain ⟨m,a,j,v,f⟩ := Siren.growth p w h n
  obtain ⟨k,e⟩ : ∃ k, 2^n=k+1 := ⟨2^n-1,by have := Nat.two_pow_pos n;omega⟩
  rw [e,Siren.more,List.cons_append] at f
  have g : ∃ u, (after (Siren.start p w) (m+1)).tape=true::true::u := by
    rw [Siren.add,f,Siren.pulse]
    exact ⟨_,rfl⟩
  obtain ⟨t,r,z⟩ := (pair ..).mpr g
  obtain ⟨_,lo,hi,_⟩ := z.physical.1
  exact ⟨m+1,by omega,t,by omega,r,z⟩

theorem paired (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      PairAlarm (target p).prog.size (width p) (input p w) := by
  constructor
  · intro h
    obtain ⟨m,_,t,_,r,g⟩ := pairs p w h 0
    exact ⟨m,t,r,g⟩
  rintro ⟨m,t,r,g⟩
  obtain ⟨i,_,h⟩ := (show Twin p w m t r from g).prior
  exact ⟨i,h⟩

end Rule30.Rotor.Front.Pair.Compass.Swing
