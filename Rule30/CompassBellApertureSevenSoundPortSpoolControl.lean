import Rule30.CompassBellApertureSevenSoundPortSpoolPrint

/-! At every ordinary write, changing only the physical head turns
the station into a lock. At the first generated read the entire
spatial change of tape is exactly one leading zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Packet
open Stride (lane rail)
open Watched.Control.Seven.Edge

def veto (x : Row) (b : Int) := Sentry.flip x (b+6)

variable {x : Row} {b : Int} {r i k : Nat} {a : Bool}

theorem same (x : Row) (b : Int) : head (veto x b) b= !head x b ∧
    ∀j,j≠b+6 → veto x b j=x j :=
  ⟨by simp [head,veto,Sentry.flip,Tower.trial],fun j n=>by simp [veto,Sentry.flip,Tower.trial,n]⟩

theorem changed (h : Frame x .a i (k+1) a) : Seal (veto x (lane i)) (lane i) .a := by
  obtain ⟨w,u⟩ := h.before (j:=0) (by cases a <;> simp [rail])
  rw [show lane i+lane 0=lane i by simp [lane]] at w u
  let b := lane i
  have l : Lower (veto x b) b 1 := by
    intro j
    rw [(same x b).2 _ (by omega)]
    exact w _
  have g : Has (veto x b) (b+1) 11 0x6c6 := by
    have d : ∀ j : Fin 11, (0x6c6:Nat).testBit j.val =
        if j.val=5 then !(plain .a).testBit j.val else (plain .a).testBit j.val :=
      by decide +kernel
    intro j z
    specialize d ⟨j,z⟩
    dsimp only at d
    rw [d]
    split
    · subst j
      rw [show b+1+↑(5:Nat)=b+6 by omega]
      have f := u 5 (by decide)
      rw [show lane i+1+↑(5:Nat)=lane i+6 by omega] at f
      exact (congrArg (!·) f).trans (same x b).1.symm
    rw [(same x b).2 _ (by omega)]
    exact u _ z
  refine ⟨⟨l,0x6c6,by decide,g⟩,fun _=>?_⟩
  change veto x b (b+6)=false ∧ veto x b (b+7)=true
  rw [show b+6=b+1+↑(5:Nat) by omega,show b+7=b+1+↑(6:Nat) by omega,
    ←g 5 (by decide),←g 6 (by decide)]
  exact ⟨rfl,rfl⟩

theorem off (h : Frame x .a i (k+1) a) :
    ¬Sound.alarmBit.eventually (veto x (lane i)) := by
  have e := (changed h).1
  have v := e.forever (13*i)
  have s := Stride.lowerMany e.1 (13*i)
  rw [show lane i-41*↑(13*i:Nat)=0 by unfold lane;omega] at s v
  rintro ⟨t,f⟩
  exact (Stride.quietFace s (u:=t) (fun j _=>v j)).2 t (by omega) f

theorem diverted (h : Frame x .a i (k+1) a) (l : 0<i) :
    Frame (veto x (lane i)) .a i 0 true := by
  refine ⟨?_,fun _ _=>rfl,fun _ _=>l⟩
  rw [show lane i+lane (rail 0 true)=lane i by simp [lane,rail]]
  exact changed h

theorem contrast (h : Frame x .a i (k+1) a) (l : 0<i) :
    let b := lane i
    let y := veto x b
    head x b=true ∧ output x b=[true,false] ∧
    head y b=false ∧ output y b=[] ∧
    head (run x 5) b=false ∧ output (run x 5) b=[] ∧
    head (run y 5) b=true ∧ output (run y 5) b=[true,false] := by
  have u := diverted h l
  have z := h.nextB h.bar
  have v := u.nextB (by rintro ⟨⟩)
  dsimp only
  simp only [output,pair,h.initial.h,h.initial.u,h.initial.e,u.last.h,u.last.u,u.last.e,
    z.initial.h,z.initial.u,z.initial.e,v.last.h,v.last.u,v.last.e]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem allWrites (r j : Nat) (l : j<2*r) :
    let b := lane j
    let x := run (seed r false) (time j)
    scan r false (4*j)=⟨time j,b⟩ ∧ printed r false (4*j)=[true,false] ∧
    output (veto x b) b=[] ∧ ¬Sound.alarmBit.eventually (veto x b) := by
  have d : j<limit r false := l
  obtain ⟨s,_,f⟩ := atLap r false (.inr rfl) j (Nat.le_of_lt d)
  rw [show limit r false-j=limit r false-j-1+1 by omega] at f
  refine ⟨s,(ordinaryPrint (.inr rfl) d).1,?_,off f⟩
  dsimp only
  rw [output,pair,(same _ _).1,f.initial.h]
  simp [top]

theorem midpoint (r : Nat) (l : 0<r) :
    let b := lane r
    let x := run (seed r false) (time r)
    let y := veto x b
    scan r false (4*r)=⟨time r,b⟩ ∧ scan r true (4*r)=⟨time r,b⟩ ∧
    Correct x b (source r false (4*r)) ∧ Correct y b (source r true (4*r)) ∧
    Reads x b (history r false (4*r)) ∧ Reads y b (false::history r false (4*r)) ∧
    output x b=[true,false] ∧ output y b=[] ∧
    output (run x 5) b=[] ∧ output (run y 5) b=[true,false] ∧
    Sound.alarmBit.eventually x ∧ ¬Sound.alarmBit.eventually y := by
  have d : r<limit r false := by simp [limit];omega
  obtain ⟨u,e,f⟩ := atLap r false (.inl l) r (by omega)
  obtain ⟨v,h,_⟩ := atLap r true (.inl l) r (by simp [limit])
  rw [show limit r false-r=limit r false-r-1+1 by omega] at f e
  rw [show limit r true-r=0 by simp [limit]] at h
  obtain ⟨a,b,c,g,_⟩ := generated r l
  have w := diverted f l
  have z := contrast f l
  refine ⟨u,v,by rw [e];exact f.correct,by rw [h];exact w.correct,
    ?_,?_,z.2.1,z.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.2,?_,off f⟩
  · rw [←c,e]
    exact f.reads
  · rw [a,←b,←g,h]
    exact w.reads
  have p := (firstBreak r).first.1
  rw [show 259+6708*r=time r+(24+5031*r) by unfold time;omega,run_add] at p
  exact ⟨_,p⟩

theorem continueAfter (r : Nat) (l : 0<r) (j : Nat) :
    let b := lane r
    let y := veto (run (seed r false) (time r)) b
    let d := walk y ⟨0,b⟩ j
    Correct (run y d.t) d.b (source r true (4*r+j)) := by
  have f := (atLap r false (.inl l) r (by simp [limit];omega)).2.2
  rw [show limit r false-r=r-1+1 by simp [limit];omega] at f
  have z := (atLap r true (.inl l) r (by simp [limit])).2.1
  rw [show limit r true-r=0 by simp [limit]] at z
  rw [source,sourceAdd]
  unfold source at z
  rw [z]
  exact (follow _ ⟨0,lane r⟩ (diverted f l).loaded j).correct

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
