import Rule30.TrackNativePacket

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

theorem view {u : Word} (h : u≠[]) {p : Wire} (c : Channel u p) :
    (fun t => p (epoch u+t))=TrackCable.code u := by
  funext t
  have x := ((receipt h (TrackRay.age u t)).mp (c _ (TrackRay.age u t))).2
  have y : (p (epoch u+t)).high=(TrackCable.code u t).high :=
    Bool.eq_iff_iff.mpr (x.1.trans (TrackCable.grade h (t:=t) (j:=level (epoch u+t)) rfl).symm)
  have e : (3*u.length≤level (epoch u+t) ∧ ∃i,epoch u+t=2^i) ↔ ∃i,epoch u+t=2^i := by
    refine ⟨And.right,fun f => ⟨?_,f⟩⟩
    exact Nat.le_of_not_gt (fun a => cutoffPower h (Nat.le_add_right _ _) a f)
  have z : (p (epoch u+t)).fresh=(TrackCable.code u t).fresh :=
    Bool.eq_iff_iff.mpr (x.2.trans (e.trans ((TrackCable.pulse h).trans (exactRecord h)).symm))
  exact (show ∀a b : Message,a.high=b.high → a.fresh=b.fresh → a=b by
    intro a b;cases a;cases b;simp;exact And.intro) _ _ y z

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

/-- The filtered and unfiltered channels cross the same n cells.
The first accepted packet starts an ordinary Cable receiver at -n.
Its reply crosses those n cells once more to fixed site zero. -/
def Stop (u : Word) (P : CTS.Program) (T : Nat) :=
  ∃p a d,Channel u p ∧ FirstAge u a ∧
    TrackCable.Output (date u a+u.length) (fun t => p (a+t)) P d ∧ T=d+u.length

variable {u : Word} (h : u≠[]) {P : CTS.Program}

include h in
theorem detector (P : CTS.Program) :
    (∃n,Stop u P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨n,p,a,d,c,f,w,z⟩
    rw [(activated ..).mp f] at w
    rw [view h c] at w
    exact TrackCable.verify h (TrackCable.init h P) w
  intro z
  obtain ⟨p,c⟩ := existsChannel h
  obtain ⟨d,w⟩ := TrackCable.arrive (start:=date u (epoch u)+u.length) h (TrackCable.init h P) z
  exact ⟨_,p,epoch u,d,c,(activated ..).mpr rfl,by rw [view h c];exact w,rfl⟩

include h in
theorem sole {n s : Nat} (v : Stop u P n) (w : Stop u P s) : n=s := by
  obtain ⟨p,a,d,c,f,e,rfl⟩ := v
  obtain ⟨q,b,k,g,j,l,rfl⟩ := w
  rw [(activated ..).mp f] at e
  rw [(activated ..).mp j] at l
  rw [view h c] at e
  rw [view h g] at l
  rw [TrackCable.unique e l]

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    (∃T,Stop (Twin.Fixed.seed p s) Twin.Fixed.program T) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (detector (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ¬Stop (Twin.Fixed.seed p s) Twin.Fixed.program T :=
  fun e => g ((fixed p s).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃T,∀t,Stop (Twin.Fixed.seed p s) Twin.Fixed.program t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => sole (nonempty p s) w v,by rintro rfl;exact v⟩⟩


theorem active (g : ¬Halts (Two.step p) (Two.stopped p) s) :
    let u := Twin.Fixed.seed p s
    ∀k,u.length≤k →
      let a := launch (3*k) (TrackRay.command Twin.Fixed.program u k)
      ¬New u a ∧ ∃b v,TrackRay.command Twin.Fixed.program u k=b::v ∧
        Trial u (a+2^(3*k)) (3*k) b ∧ Trial u (a+3*2^(3*k)) (3*k) (!b) := by
  dsimp only
  intro k l
  have h := nonempty p s
  have v : TrackRay.command Twin.Fixed.program (Twin.Fixed.seed p s) k≠[] :=
    fun z => g ((Twin.Fixed.correct p s).mp ⟨k,z⟩)
  refine ⟨fun x => v ((terminal h l).mp x),?_⟩
  obtain ⟨b,w,f⟩ := List.exists_cons_of_ne_nil v
  refine ⟨b,w,f,?_⟩
  rw [f];exact dual (wide h l) rfl

end Rule30.TrackNative
