import Rule30.TrackLyricWestCuts

/-! A fixed clock and the dyadic epoch cannot distinguish all inputs
on slow eastward paths. This includes predicates of infinite forward
wedges. The timestamp within the epoch is only available modulo m. -/
namespace Rule30.TrackLyric.West.Cuts
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1200

variable (p : CTS.Program) {g : Nat → Int} {m k : Nat}

theorem advance {z u : Word} (a : z <+: u) (l : 1≤z.length) (y : k≤z.length) :
    ∃i,Queue.stamp p u=Queue.stamp p z+2^k*i := by
  obtain ⟨i,b⟩ := Epoch.extra p l a
  obtain ⟨d,e⟩ := Nat.pow_dvd_pow 2 (show k≤2*z.length+1 by omega)
  exact ⟨d*i,by rw [b,e,Nat.mul_assoc]⟩

theorem delays (h : 0<m) (c : recurs m k) (s : Epoch.slow g) (w : Nat) :
    ∃N : Nat,∀(z u v : Word),1≤z.length → k≤z.length → z <+: u → z <+: v →
      ∀t : Nat,N≤t.log2 → ∃r : Nat,r.log2=t.log2 ∧ r%m=t%m ∧
        Epoch.scene g w ((Queue.code p).row u) t=Epoch.scene g w ((Queue.code p).row v) r := by
  obtain ⟨N,f⟩ := s (Queue.stop p+w+↑(3*m:Nat))
  refine ⟨N+m+1,fun z u v l y a b t d => ?_⟩
  obtain ⟨i,j⟩ := advance p a l y
  obtain ⟨r,q⟩ := advance p b l y
  let a1 := (t.log2-m-1)/2
  have dep : Queue.stop p+g t.log2+w<↑(3*a1:Nat) := by
    have := f t.log2 (by omega)
    unfold a1
    omega
  obtain ⟨x,e,o,f1,f2,tr⟩ := matchClock h c (2*a1+1) t.log2 i r t (by unfold a1;omega)
  refine ⟨x,e,o,?_⟩
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  exact Epoch.copies (Three.blank (Epoch.east p) a1) g w _ _ (by rw [e]) dep
    ⟨f1,f2,by rw [j,q];omega⟩

theorem transfers (h : 0<m) (s : Epoch.slow g) (w : Nat) :
    ∃M : Nat,∀(z u v : Word),M≤z.length → z <+: u → z <+: v → ∀t : Nat,
      ∃r : Nat,r.log2=t.log2 ∧ r%m=t%m ∧
        Epoch.scene g w ((Queue.code p).row u) t=Epoch.scene g w ((Queue.code p).row v) r := by
  obtain ⟨d,_,c⟩ := recurring h
  obtain ⟨N,f⟩ := delays p h c s w
  obtain ⟨M,b,r⟩ := Epoch.earlyBound (fun i => Queue.stop p+g i+w) N
  refine ⟨M+d,fun z u v l a q t => ?_⟩
  by_cases e : N≤t.log2
  · exact f z u v (by omega) (by omega) a q t e
  have y : Queue.stop p+g t.log2+w<M := r t.log2 (by omega)
  exact ⟨t,rfl,rfl,Epoch.initial p w (by omega) a q t (by omega)⟩

def lit (g : Nat → Int) (w m : Nat)
    (test : Nat → Nat → (Nat → Nat → Bool) → Prop) (x : Row) :=
  ∃t : Nat,test t.log2 (t%m) (Epoch.scene g w x t)

theorem finite (h : 0<m) (s : Epoch.slow g) (w : Nat) :
    ∃M : Nat,∀(z u v : Word),M≤z.length → z <+: u → z <+: v →
      ∀test,lit g w m test ((Queue.code p).row u) ↔ lit g w m test ((Queue.code p).row v) := by
  obtain ⟨M,hM⟩ := transfers p h s w
  refine ⟨M,fun z u v a b d test => ?_⟩
  constructor
  · rintro ⟨t,r⟩
    obtain ⟨u,e,o,f⟩ := hM z u v a b d t
    exact ⟨u,by rw [e,o,←f];exact r⟩
  rintro ⟨t,r⟩
  obtain ⟨v,e,o,f⟩ := hM z v u a d b t
  exact ⟨v,by rw [e,o,←f];exact r⟩

def clip (w height : Nat) (x : Row) (t : Nat) (d : Fin height) (i : Nat) :=
  run x (t+d.val) (Slots.path p t-w+i)

def spot (w height m : Nat) (test : Nat → Nat → (Fin height → Nat → Bool) → Prop) (x : Row) :=
  ∃t : Nat,test t.log2 (t%m) (clip p w height x t)

theorem crop (w height m : Nat) (test : Nat → Nat → (Fin height → Nat → Bool) → Prop)
    (x : Row) : spot p w height m test x ↔
      lit (back p) (w+height) m (fun n r v => test n r (Epoch.crop height v)) x := by
  unfold spot lit
  simp only [Epoch.cropped]
  have a (t : Nat) : clip p w height x t=Epoch.look (back p) w height x t := by
    funext d i
    rw [clip,Epoch.look,pathEq]
  simp only [a]

theorem localClip (h : 0<m) (w height : Nat) :
    ∃M : Nat,∀(z u v : Word),M≤z.length → z <+: u → z <+: v →
      ∀test,spot p w height m test ((Queue.code p).row u) ↔
        spot p w height m test ((Queue.code p).row v) := by
  obtain ⟨M,hM⟩ := finite p h (slow p) (w+height)
  exact ⟨M,fun z u v a b d test => by rw [crop,crop];exact hM z u v a b d _⟩

end Rule30.TrackLyric.West.Cuts
