import Rule30.DoubleRelayBobbinTrackBurst
import Rule30.DoubleRelayBobbinTrackGrowth

/-! The odd-index half of any substitution turn on a live trajectory
contains one marker per short frame. Even the last possible marker of
one cell followed by the first possible marker of another leaves a
bounded low interval. No lower bound on high density is assumed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} (a : Alphabet α) (c : Controller α)

def threshold := 41*a.B+2

private theorem marker (s : Sym α) (v : List (Sym α)) :
    (a.tape c [true] (s::v))[a.place s]?=some true := by
  rw [tape_cons,block,frame,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by rw [Z_length];exact Nat.le_refl _),Z_length,Nat.sub_self]
  rfl

theorem low_interval (v : List (Sym α)) (i n : Nat)
    (d : ∀r,r<n → (a.tape c [true] v)[i+r]?=some false) :
    n≤20*a.B+a.B/2 := by
  induction v generalizing i with
  | nil =>
    by_cases h : n=0
    · omega
    have := d 0 (by omega)
    simp [tape] at this
  | cons s v ih =>
    let u := a.block c [true] s
    have len : u.length=1+width c a.B s := a.block_length c [true] s
    have h := width_hi c a.B s
    by_cases p : u.length≤i
    · apply ih (i-u.length)
      intro r hr
      have t := d r hr
      rw [tape_cons,List.getElem?_append_right (show u.length≤i+r by omega),
        show i+r-u.length=i-u.length+r by omega] at t
      exact t
    have e := a.inside s
    by_cases b : i≤a.place s
    · have z : i+n≤a.place s := by
        apply Classical.byContradiction
        intro f
        have t := d (a.place s-i) (by omega)
        rw [Nat.add_sub_of_le b,a.marker] at t
        contradiction
      omega
    cases v with
    | nil =>
      by_cases b : n=0
      · omega
      have t := (List.getElem?_eq_some_iff.mp (d (n-1) (by omega))).choose
      rw [tape_cons,show a.tape c [true] []=[] from rfl,List.append_nil] at t
      change i+(n-1)<u.length at t
      omega
    | cons y v =>
      have g := a.inside y
      apply Classical.byContradiction
      intro b
      have t := d (u.length+a.place y-i) (by omega)
      rw [Nat.add_sub_of_le (show i≤u.length+a.place y by omega),tape_cons,
        List.getElem?_append_right (Nat.le_add_right u.length _),Nat.add_sub_cancel_left,
        a.marker] at t
      contradiction

private theorem projection {P u w : Word} {k j : Nat}
    (d : u.length%2^(k+2)=2^k) (t : j<k+2)
    (f : (machine P).state (false,u) j=(true,w)) :
    thin w.tail=pick (2^(k+2)) (2^(k+1)) u := by
  have e : u.length=2^k*(4*(u.length/2^(k+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters k).1,←d,Nat.div_add_mod]
  by_cases h : j≤k
  · rw [show 2^k=2^j*2^(k-j) by rw [←Nat.pow_add,Nat.add_sub_of_le h],Nat.mul_assoc] at e
    obtain ⟨v,r,_,_⟩ := down P u j _ e
    rw [r] at f
    exact False.elim (Bool.false_ne_true (Prod.mk.inj f).1)
  rw [show j=k+1 by omega] at f
  obtain ⟨v,r,_,q⟩ := half_selection P u k _ e
  rw [f] at r
  obtain rfl := (Prod.mk.inj r).2
  apply List.ext_getElem?
  intro i
  rw [thin_tail,q,pick_at_of_pos (Nat.two_pow_pos _),show 2*(2*i+1)=4*i+2 by omega,
    Nat.mul_add,←Nat.mul_assoc,←(quarters k).1,←Nat.pow_succ]

theorem substitution {w : List α} {u z : Word} (j : Nat)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n, iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))
    (r : a.Represents c w u)
    (g : ¬Halts (step c) (·=[]) w)
    (t : (machine (a.program c)).state (false,u) j=(true,z)) :
    ∃v,thin z.tail=a.tape c [true] v := by
  induction j using Nat.strongRecOn generalizing w u with
  | ind j ih =>
    have hw : Ready c w := safe 0 (a.active c r)
    have live : kind c w≠.halt := fun b => g ⟨1,by rw [iterateSource,iterateSource,step,b]⟩
    obtain ⟨v,p,rfl⟩ := r
    obtain ⟨y,f,h⟩ := trace c (a.extra c) ne hw p
    obtain ⟨k,m,o⟩ := entry_case a c w
    have q := a.end_offset c f
    rw [m,o] at q
    have l := finish_mod q
    have d := a.scan_live c f ((entry_live c w).mpr live)
    rw [scan,m,o] at d
    by_cases b : j<k+2
    · exact ⟨y,(projection l b t).trans d⟩
    rw [show j=k+2+(j-(k+2)) by omega,Machine.advance,selected _ _ _ l,
      Select,d,restore] at t
    apply ih (j-(k+2)) (by omega) (w:=step c w) (u:=a.raw c y)
      (fun n => safe (n+1)) ⟨y,h live,rfl⟩ _ t
    rintro ⟨n,r⟩
    exact g ⟨n+1,r⟩

theorem burst_sound {w : List α} {u : Word} {j n : Nat}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀i, iterateSource (step c) w i≠[] → Ready c (iterateSource (step c) w i))
    (r : a.Represents c w u) (size : a.threshold≤n)
    (b : Burst (boundary (a.program c) u) j n) : Halts (step c) (·=[]) w := by
  apply Classical.byContradiction
  intro g
  have h := bridge c (a.program c) (a.Represents c)
    (fun _ _ t => a.nonempty c t) (fun _ _ t => a.active c t)
    (fun _ _ e t => a.simulate c ne e t) safe r (a.active c r)
  rw [threshold] at size
  obtain ⟨k,z,i,p,d⟩ := Burst.isolate (a.program_pos c) (by omega) (mt h.mp g) b
  obtain ⟨v,f⟩ := a.substitution c k ne safe r g p
  have e : n/2≤20*a.B+a.B/2 := by
    apply a.low_interval c v (i/2)
    intro t lt
    rw [←f,thin_tail,show 2*(i/2+t)+1=i+(2*t+1-i%2) by omega]
    exact d _ (by omega)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
